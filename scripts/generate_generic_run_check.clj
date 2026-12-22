(ns generate-generic-run-check
  (:require [clojure.edn :as edn]
            [clojure.string :as str]
            [futon2.aif.generic.run-record :as run-record]
            [generic-record-emit :refer [sha256 rational emit-record]]))

(def fixture-sha
  "4cd61177ba706699dbfa4de957167e77da31e37f1c56f2af8783a6e557f8364a")
(def full-fixture-sha
  "9e1f65a82c15e7abc34575f1dc51744221de77797a5780ae4a6b687600a69568")
(def begin-marker "-- BEGIN GENERATED GENERIC RUN CHECK")
(def end-marker "-- END GENERATED GENERIC RUN CHECK")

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
             (apply str (map #(emit-record [4 2 2 2 2] (:name %) (:record %) false) cases))
             (apply str (map #(theorem % delta-l) cases))
             "/-! ## Full count-derived record\n\n"
             "The smoothing-trust-boundary case is accepted because `QRunState` checks only\n"
             "that the stored smoothed belief is a distribution; acceptance is not evidence\n"
             "that it is the independently correct smoother. -/\n\n"
             (apply str (map #(emit-record [4 2 2 2 2] (:name %) (:record %) true) full-cases))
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
