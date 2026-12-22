(ns generate-generic-run-precise
  (:require [clojure.edn :as edn]
            [clojure.string :as str]
            [futon2.aif.generic.precise-record :as precise]
            [generic-record-emit :as emit]))

(def pins
  {"switching.edn" "1c25240317b11e995b4098669f16453028999fc63286b143d6d88afffdc5d7bf"
   "counts-switching.edn" "48c3d1ea8b503de61055ab7aaa922e19dd5bb42b4a3e4beeaa3d341603b04cdd"
   "arithmetic.edn" "14a53c63df6d7c1b3f1a6f76d4dbce4d62789655182c26d82af159fe7368c301"
   "switching-nothing.edn" "f69208f80d0b3acecade2067c1fc0f01ac799896d6257bfd862a28895e62ef0d"})

(defn dimensions [r]
  (let [dims (mapv (fn [s] [(count (:E s)) (count (:D s)) (count (:W s))
                             (count (:B s)) (dec (count (:C s)))]) (:step r))]
    (when (or (empty? dims) (not (apply = dims)))
      (throw (ex-info "step dimensions disagree" {:dimensions dims})))
    (first dims)))

(defn cell [x]
  (let [[a b] (:cell x)]
    (str "{ a := " (emit/rational a) ", b := " (emit/rational b)
         ", m := " (:m x) ", k := " (:k x) ", p := " (:p x)
         ", sPost := " (emit/rational (:s-post x))
         ", sPrior := " (emit/rational (:s-prior x)) " }")))

(defn exact-cert [t]
  (let [nf (count (:f-value t)) ng (count (:g-value t))]
    (str ".exact " nf " " ng " ⟨"
         (emit/fin-vector (:f-class t) str) ", "
         (emit/fin-vector (:g-class t) str) ", "
         (emit/fin-vector (:f-value t) #(emit/option % emit/rational)) ", "
         (emit/fin-vector (:g-value t) emit/rational) ", "
         (emit/fin-vector (:W t) #(emit/fin-vector % emit/rational)) "⟩")))

(defn cert [s]
  (if (contains? s :up)
    (str ".walk ⟨" (:up s) ", ["
         (str/join ", " (map cell (:zero-excluded-cells s))) "], "
         (cell (:far-witness s)) "⟩")
    (if-let [t (:exact-table s)] (exact-cert t)
      (throw (ex-info "step has no precision certificate" {:step (:step s)})))))

(defn certs [r] (emit/fin-vector (:step r) cert))
(defn valid? [r]
  (true? (:valid (precise/check-run-precise r (:delta r) (:delta-l r) (:n r) (:delta-beta r)))))

(defn walk-width
  "Width of step i's walk bracket, recomputed from the walk (never :beta-bracket).
  M2 sets delta-beta to half of it, so the mutation narrows whatever delta-beta
  the pinned record carries."
  [r i]
  (let [step (get-in r [:step i])
        [lo hi] (:bracket (precise/check-walk step (precise/walk-from-step step)))]
    (- hi lo)))

(defn cases [rs]
  (let [a (rs "arithmetic.edn") c (rs "counts-switching.edn") s (rs "switching.edn")]
    [{:id "u1_switching" :r s} {:id "u2_counts_switching" :r c}
     {:id "u3_arithmetic" :r a} {:id "u4_switching_nothing" :r (rs "switching-nothing.edn")}
     {:id "m1_flip_up" :r (update-in a [:step 1 :up] not)}
     {:id "m2_narrow_delta" :r (assoc a :delta-beta (/ (walk-width a 1) 2))}
     {:id "m3_head_off_prior" :r (update-in a [:step 1 :zero-excluded-cells 0 :cell 0] + 1/10000)}
     {:id "m4_far_same_sign" :r (assoc-in a [:step 1 :far-witness]
                                           (get-in a [:step 1 :zero-excluded-cells 0]))}
     {:id "m5_beta_outside" :r (assoc-in c [:step 1 :beta] 2)}
     {:id "m6_wrong_W" :r (update-in s [:step 1 :exact-table :W 0 0] + 1)}
     {:id "m7_wrong_g" :r (update-in s [:step 1 :exact-table :g-value 0] + 1)}
     {:id "m8_negative_delta" :r (assoc s :delta-beta -1)}
     {:id "m9_beta_bracket_ignored" :r (assoc-in a [:step 1 :beta-bracket] [7 9])}]))

(defn theorem [{:keys [id r]}]
  (str "theorem " id " : " id "Record.checkRunPrecise (" (emit/rational (:delta r)) ") ("
       (emit/rational (:delta-l r)) ") " (:n r) " " id "Certs ("
       (emit/rational (:delta-beta r)) ") = " (valid? r) " := by decide +kernel\n\n"))

(defn -main [dir out]
  (let [rs (into {} (for [[f sha] pins
                          :let [p (str dir "/" f)]]
                      (do (when-not (= sha (emit/sha256 p))
                            (throw (ex-info "fixture sha mismatch" {:file f})))
                          [f (edn/read-string (slurp p))])))
        cs (mapv #(assoc % :expected (valid? (:r %))) (cases rs))]
    (doseq [{:keys [id r expected]} cs]
      (when-not (= [4 2 2 2 2] (dimensions r))
        (throw (ex-info "unexpected dimensions" {:case id :dimensions (dimensions r)})))
      (println id expected))
    (spit out (str "import DarkTower.AIF.RationalPrecisionClause\n\n"
                   "/-! Generated TEST FIXTURES; not live data. -/\n"
                   "namespace DarkTower.WarMachine.GenericRunPrecise\nopen DarkTower.AIF\n"
                   "set_option maxHeartbeats 800000\nset_option maxRecDepth 100000\n\n"
                   "def erasedStatus : QuantityStatus := .declaredNeutral\n\n"
                   (apply str (for [{:keys [id r]} cs]
                                (str (emit/emit-record (dimensions r) (str id "Record") r false)
                                     "def " id "Certs : Fin 3 → PrecisionCert 4 := " (certs r) "\n\n")))
                   (apply str (map theorem cs)) "end DarkTower.WarMachine.GenericRunPrecise\n"))))

(apply -main *command-line-args*)
