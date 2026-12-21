(ns generate-generic-run-check
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.string :as str]
            [futon2.aif.generic.run-record :as run-record])
  (:import [java.security MessageDigest]))

(def fixture-sha
  "4cd61177ba706699dbfa4de957167e77da31e37f1c56f2af8783a6e557f8364a")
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

(defn emit-record [name record]
  (let [steps (:step record)]
    (str "def " name " : QTrialRecord 4 2 2 2 2 :=\n"
         "{ stop := " (:stop record) "\n"
         "  step := " (fin-vector steps #(str "(some\n" (emit-step %) ")")) "\n"
         "  rcv := " (fin-vector (:rcv record) emit-rcv) "\n"
         "  logs := " (fin-vector (:logs record) emit-log) "\n"
         "  smoothed := " (fin-vector (:smoothed record)
            #(option % (fn [v] (fin-vector v rational)))) "\n"
         "  etaA := 0, etaC := 0, etaE := 0\n"
         "  omegaA := 0, omegaC := 0, omegaD := 0, omegaE := 0\n"
         "  testValue := " (fin-vector (:testValue record) #(option % rational)) "\n"
         "  testBound := " (rational (:testBound record)) "\n"
         "  wholeCounts := none\n"
         "  dBefore := ![0, 0], dAfter := ![0, 0]\n"
         "  eBefore := ![0, 0, 0, 0], eAfter := ![0, 0, 0, 0]\n"
         "  dHanded := none }\n\n")))

(defn valid? [record]
  (= :valid (:run (run-record/check-run-valid record))))

(defn mutate-posterior [record]
  (update-in record [:step 2 :posterior 0] + 1/10))

(defn mutate-log [record]
  (update-in record [:logs 1 :logA 0 0] + 1))

(defn mutate-early-test [record]
  (assoc-in record [:testValue 1] (:testBound record)))

(defn theorem [{:keys [theorem name delta expected lean-expected]} delta-l]
  (let [lean-expected (if (nil? lean-expected) expected lean-expected)
        clj-name (str theorem "_clojure")]
    (str "def " clj-name " : Bool := " expected "\n\n"
         "theorem " theorem " : " name ".checkRun (" (rational delta) ") ("
         (rational delta-l) ") 64 = " lean-expected " := by decide +kernel\n\n"
         (when (not= expected lean-expected)
           (str "/-- Clojure accepts this changed top-level log, but Lean checks and refuses it. -/\n"
                "theorem " theorem "_disagrees : " name ".checkRun ("
                (rational delta) ") (" (rational delta-l) ") 64 ≠ " clj-name
                " := by decide +kernel\n\n")))))

(defn -main [& [record-path output-path]]
  (when-not (= fixture-sha (sha256 record-path))
    (throw (ex-info "fixture sha256 mismatch"
                    {:expected fixture-sha :actual (sha256 record-path)})))
  (let [base (edn/read-string (slurp record-path))
        delta (:delta base)
        delta-l (:delta-l base)
        small-delta (* delta 999/1000)
        cases [{:name "recordAtDelta" :theorem "record_at_delta_agrees"
                :record base :delta delta}
               {:name "recordAtSmallerDelta" :theorem "record_at_smaller_delta_agrees"
                :record (assoc base :delta small-delta) :delta small-delta}
               {:name "recordPosteriorStep2Changed" :theorem "posterior_step2_changed_agrees"
                :record (mutate-posterior base) :delta delta}
               {:name "recordLogStep1Changed" :theorem "log_step1_changed_lean_refuses"
                :record (mutate-log base) :delta delta :lean-expected false}
               {:name "recordEarlyTestAtBound" :theorem "early_test_at_bound_agrees"
                :record (mutate-early-test base) :delta delta}]
        cases (mapv #(assoc % :expected (valid? (:record %))) cases)
        generated
        (str begin-marker "\n"
             (apply str (map #(emit-record (:name %) (:record %)) cases))
             (apply str (map #(theorem % delta-l) cases))
             end-marker)
        source (slurp output-path)
        pattern (re-pattern (str "(?s)" (java.util.regex.Pattern/quote begin-marker)
                                 ".*?" (java.util.regex.Pattern/quote end-marker)))]
    (doseq [{:keys [name expected]} cases]
      (println name expected))
    (spit output-path (str/replace source pattern generated))))

(apply -main *command-line-args*)
