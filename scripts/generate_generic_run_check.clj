(ns generate-generic-run-check
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.string :as str]
            [futon2.aif.generic.run-record :as run-record])
  (:import [java.security MessageDigest]))

(def fixture-sha
  "4cd61177ba706699dbfa4de957167e77da31e37f1c56f2af8783a6e557f8364a")
(def full-fixture-sha
  "9e1f65a82c15e7abc34575f1dc51744221de77797a5780ae4a6b687600a69568")
(def begin-marker "-- BEGIN GENERATED GENERIC RUN CHECK")
(def end-marker "-- END GENERATED GENERIC RUN CHECK")

(defn sha256 [path]
  (let [digest (MessageDigest/getInstance "SHA-256")]
    (with-open [in (io/input-stream path)]
      (let [buffer (byte-array 65536)]
        (loop []
          (let [n (.read in buffer)]
            (when (pos? n)
              (.update digest buffer 0 n)
              (recur))))))
    (format "%064x" (BigInteger. 1 (.digest digest)))))

(defn rational [x]
  (cond
    (integer? x) (str x)
    (ratio? x) (str (numerator x) " / " (denominator x))
    :else (throw (ex-info "not an exact rational" {:value x}))))

(defn fin-vector [xs emit]
  (str "![" (str/join ", " (map emit xs)) "]"))

(defn option [x emit]
  (if (nil? x) "none" (str "some (" (emit x) ")")))

(defn status [x]
  (cond
    (= x :computed) ".computed"
    (= (:kind x) :reducedIdenticallyZero)
    (str ".reducedIdenticallyZero " (pr-str (:reduction x)))
    :else "erasedStatus"))

(defn recorded [x emit]
  (str "{ value := " (emit (:value x)) ", status := " (status (:status x)) " }"))

(defn emit-step [step]
  (str "  { step := " (:step step) "\n"
       "    A := " (fin-vector (:A step) #(fin-vector % rational)) "\n"
       "    B := " (fin-vector (:B step) #(fin-vector % (fn [row] (fin-vector row rational)))) "\n"
       "    D := " (fin-vector (:D step) rational) "\n"
       "    W := " (fin-vector (:W step) #(fin-vector % rational)) "\n"
       "    C := " (fin-vector (:C step) #(fin-vector % rational)) "\n"
       "    E := " (fin-vector (:E step) #(recorded % rational)) "\n"
       "    logE := " (fin-vector (:logE step) rational) "\n"
       "    beta0 := " (rational (:beta0 step)) "\n"
       "    policy := " (fin-vector (:policy step) #(fin-vector % rational)) "\n"
       "    obs := " (:obs step) "\n"
       "    priorUnder := " (fin-vector (:priorUnder step) #(option % (fn [v] (fin-vector v rational)))) "\n"
       "    FBefore := " (fin-vector (:FBefore step) #(option % rational)) "\n"
       "    logEvidence := " (fin-vector (:logEvidence step) #(option % rational)) "\n"
       "    belief := " (fin-vector (:belief step) #(option % (fn [v] (fin-vector v rational)))) "\n"
       "    F := " (fin-vector (:F step) #(recorded % (fn [v] (option v rational)))) "\n"
       "    risk := " (fin-vector (:risk step) #(recorded % rational)) "\n"
       "    ambiguity := " (fin-vector (:ambiguity step) #(recorded % rational)) "\n"
       "    novelty := " (fin-vector (:novelty step) #(recorded % rational)) "\n"
       "    G := " (fin-vector (:G step) rational) "\n"
       "    logPosterior := " (fin-vector (:logPosterior step) #(option % rational)) "\n"
       "    posterior := " (fin-vector (:posterior step) rational) "\n"
       "    logPrior := " (fin-vector (:logPrior step) #(option % rational)) "\n"
       "    policyPrior := " (fin-vector (:policyPrior step) rational) "\n"
       "    beta := " (rational (:beta step)) "\n"
       "    stateEstimate := " (fin-vector (:stateEstimate step) rational) "\n"
       "    action := " (option (:action step) str) "\n"
       "    handedDown := " (option (:handedDown step) #(fin-vector % rational)) "\n"
       "    handedFirst := " (option (:handedFirst step) #(fin-vector % rational)) " }") )

(defn emit-rcv [rcv]
  (case (:kind rcv)
    :said (str "some (.said " (:value rcv) ")")
    :nothing "some .nothing"
    (throw (ex-info "fixture has unsupported received form" {:rcv rcv}))))

(defn emit-log [log]
  (str "{ logA := " (fin-vector (:logA log) #(fin-vector % rational))
       ", logC := " (fin-vector (:logC log) #(fin-vector % rational))
       ", logPred := "
       (fin-vector (:logPred log) #(fin-vector % (fn [row] (fin-vector row rational)))) " }"))

(defn emit-whole-counts [whole]
  (str "some { aBefore := " (fin-vector (:aBefore whole) #(fin-vector % rational))
       ", aAfter := " (fin-vector (:aAfter whole) #(fin-vector % rational))
       ", cBefore := " (fin-vector (:cBefore whole) rational)
       ", cAfter := " (fin-vector (:cAfter whole) rational) " }"))

(defn emit-record [name record real-learning?]
  (let [steps (:step record)]
    (str "def " name " : QTrialRecord 4 2 2 2 2 :=\n"
         "{ stop := " (:stop record) "\n"
         "  step := " (fin-vector steps #(str "(some\n" (emit-step %) ")")) "\n"
         "  rcv := " (fin-vector (:rcv record) emit-rcv) "\n"
         "  logs := " (fin-vector (:logs record) emit-log) "\n"
         "  smoothed := " (fin-vector (:smoothed record)
            #(option % (fn [v] (fin-vector v rational)))) "\n"
         "  etaA := " (rational (if real-learning? (:etaA record) 0))
         ", etaC := " (rational (if real-learning? (:etaC record) 0))
         ", etaE := " (rational (if real-learning? (:etaE record) 0)) "\n"
         "  omegaA := " (rational (if real-learning? (:omegaA record) 0))
         ", omegaC := " (rational (if real-learning? (:omegaC record) 0))
         ", omegaD := " (rational (if real-learning? (:omegaD record) 0))
         ", omegaE := " (rational (if real-learning? (:omegaE record) 0)) "\n"
         "  testValue := " (fin-vector (:testValue record) #(option % rational)) "\n"
         "  testBound := " (rational (:testBound record)) "\n"
         "  wholeCounts := " (if real-learning?
                                (emit-whole-counts (:wholeCounts record)) "none") "\n"
         "  dBefore := " (fin-vector (if real-learning? (:dBefore record) [0 0]) rational)
         ", dAfter := " (fin-vector (if real-learning? (:dAfter record) [0 0]) rational) "\n"
         "  eBefore := " (fin-vector (if real-learning? (:eBefore record) [0 0 0 0]) rational)
         ", eAfter := " (fin-vector (if real-learning? (:eAfter record) [0 0 0 0]) rational) "\n"
         "  dHanded := " (if real-learning?
                            (option (:dHanded record) #(fin-vector % rational))
                            "none") " }\n\n")))

(defn valid? [record]
  (= :valid (:run (run-record/check-run-valid record))))

(defn mutate-posterior [record]
  (update-in record [:step 2 :posterior 0] + 1/10))

(defn mutate-log [record]
  (update-in record [:logs 1 :logA 0 0] + 1))

(defn mutate-early-test [record]
  (assoc-in record [:testValue 1] (:testBound record)))

(defn counts-valid? [record]
  (= :valid (:QCountsValid (run-record/check-counts-valid record))))

(defn mutate-swapped-rates [record]
  (assoc record :etaA (:etaC record) :etaC (:etaA record)))

(defn mutate-c-after [record]
  (update-in record [:wholeCounts :cAfter 0] + 1))

(defn mutate-smoothing-trust-boundary [record]
  (let [filtered (get-in record [:step 1 :stateEstimate])
        changed (assoc-in record [:smoothed 1] filtered)
        learned (#'run-record/learned-counts changed)]
    (-> changed
        (assoc-in [:wholeCounts :aAfter] (:aAfter learned))
        (assoc :dAfter (:dAfter learned)))))

(defn mutate-step1-observation [record]
  (assoc-in record [:step 1 :obs] 0))

(defn mutate-handed [record handed]
  (assoc record :dHanded handed))

(defn theorem [{:keys [theorem name delta expected]} delta-l]
  (let [clj-name (str theorem "_clojure")]
    (str "def " clj-name " : Bool := " expected "\n\n"
         "theorem " theorem " : " name ".checkRun (" (rational delta) ") ("
         (rational delta-l) ") 64 = " clj-name " := by decide +kernel\n\n")))

(defn full-theorems [{:keys [theorem name run-delta run-delta-l counts-delta
                             run-expected counts-expected full?]} delta-l]
  (let [run-delta-l (or run-delta-l delta-l)]
   (str "def " theorem "_run_clojure : Bool := " run-expected "\n"
       "def " theorem "_counts_clojure : Bool := " counts-expected "\n\n"
       "theorem " theorem "_run : " name ".checkRun (" (rational run-delta) ") ("
       (rational run-delta-l) ") 64 = " theorem "_run_clojure := by decide +kernel\n\n"
       "theorem " theorem "_counts : decide (" name ".QCountsValid ("
       (rational counts-delta) ")) = " theorem "_counts_clojure := by decide +kernel\n\n"
       (when full?
         (str "theorem " theorem "_full : " name ".check (" (rational run-delta)
              ") (" (rational run-delta-l) ") 64 = true := by decide +kernel\n\n")))))

(defn -main [& [record-path full-record-path output-path]]
  (when-not (= fixture-sha (sha256 record-path))
    (throw (ex-info "fixture sha256 mismatch"
                    {:expected fixture-sha :actual (sha256 record-path)})))
  (when-not (= full-fixture-sha (sha256 full-record-path))
    (throw (ex-info "full fixture sha256 mismatch"
                    {:expected full-fixture-sha :actual (sha256 full-record-path)})))
  (let [base (edn/read-string (slurp record-path))
        full-base (edn/read-string (slurp full-record-path))
        delta (:delta base)
        delta-l (:delta-l base)
        small-delta (* delta 999/1000)
        cases [{:name "recordAtDelta" :theorem "record_at_delta_agrees"
                :record base :delta delta}
               {:name "recordAtSmallerDelta" :theorem "record_at_smaller_delta_agrees"
                :record (assoc base :delta small-delta) :delta small-delta}
               {:name "recordPosteriorStep2Changed" :theorem "posterior_step2_changed_agrees"
                :record (mutate-posterior base) :delta delta}
               {:name "recordLogStep1Changed" :theorem "log_step1_changed_agrees"
                :record (mutate-log base) :delta delta}
               {:name "recordEarlyTestAtBound" :theorem "early_test_at_bound_agrees"
                :record (mutate-early-test base) :delta delta}]
        cases (mapv #(assoc % :expected (valid? (:record %))) cases)
        full-delta (:delta full-base)
        full-delta-l (:delta-l full-base)
        full-cases [{:name "fullRecordAtDelta" :theorem "full_record_at_delta"
                     :record full-base :run-delta full-delta :counts-delta full-delta
                     :full? true}
                    ;; Control for the δ-0 learning cases: the unmutated record
                    ;; passes QCountsValid at δ 0, so their refusals come from
                    ;; the mutation, not from δ 0 (claude-72 review, s35).
                    {:name "fullRecordCountsAtZero" :theorem "full_record_counts_at_zero"
                     :record full-base :run-delta full-delta :counts-delta 0}
                    {:name "fullRecordSwappedEtaAAndEtaC" :theorem "swapped_rates"
                     :record (mutate-swapped-rates full-base)
                     :run-delta full-delta :counts-delta 0}
                    {:name "fullRecordChangedCAfter" :theorem "changed_c_after"
                     :record (mutate-c-after full-base)
                     :run-delta full-delta :counts-delta 0}
                    {:name "fullRecordSmoothingTrustBoundary" :theorem "smoothing_trust_boundary"
                     :record (mutate-smoothing-trust-boundary full-base)
                     :run-delta full-delta :counts-delta 0}
                    {:name "fullRecordStep1ObservationChanged" :theorem "step1_observation_changed"
                     :record (mutate-step1-observation full-base)
                     :run-delta full-delta :counts-delta 0}
                    {:name "fullRecordHandedDifferent" :theorem "handed_different"
                     :record (mutate-handed full-base [1 0])
                     :run-delta full-delta :counts-delta 0}
                    {:name "fullRecordHandedNotDistribution" :theorem "handed_not_distribution"
                     :record (mutate-handed full-base [1/2 1/4])
                     :run-delta full-delta :counts-delta 0}
                    {:name "fullRecordDeltaLZero" :theorem "delta_l_zero"
                     :record (assoc full-base :delta-l 0)
                     :run-delta full-delta :run-delta-l 0 :counts-delta 0}
                    {:name "fullRecordDeltaLHalved" :theorem "delta_l_halved"
                     :record (update full-base :delta-l #(/ % 2))
                     :run-delta full-delta :run-delta-l (/ full-delta-l 2)
                     :counts-delta 0}]
        full-cases (mapv (fn [case]
                           (assoc case
                                  :run-expected
                                  (valid? (assoc (:record case)
                                                 :delta (:run-delta case)
                                                 :delta-l (or (:run-delta-l case)
                                                              full-delta-l)))
                                  :counts-expected
                                  (counts-valid? (assoc (:record case)
                                                        :delta (:counts-delta case)))))
                         full-cases)
        generated
        (str begin-marker "\n"
             (apply str (map #(emit-record (:name %) (:record %) false) cases))
             (apply str (map #(theorem % delta-l) cases))
             "/-! ## Full count-derived record\n\n"
             "The smoothing-trust-boundary case is accepted because `QRunState` checks only\n"
             "that the stored smoothed belief is a distribution; acceptance is not evidence\n"
             "that it is the independently correct smoother. -/\n\n"
             (apply str (map #(emit-record (:name %) (:record %) true) full-cases))
             (apply str (map #(full-theorems % full-delta-l) full-cases))
             end-marker)
        source (slurp output-path)
        pattern (re-pattern (str "(?s)" (java.util.regex.Pattern/quote begin-marker)
                                 ".*?" (java.util.regex.Pattern/quote end-marker)))]
    (doseq [{:keys [name expected]} cases]
      (println name expected))
    (doseq [{:keys [name run-expected counts-expected]} full-cases]
      (println name :run run-expected :counts counts-expected))
    (spit output-path (str/replace source pattern generated))))

(apply -main *command-line-args*)
