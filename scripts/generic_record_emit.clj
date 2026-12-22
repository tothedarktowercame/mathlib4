(ns generic-record-emit
  (:require [clojure.java.io :as io]
            [clojure.string :as str])
  (:import [java.security MessageDigest]))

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

(defn fin-vector [xs emit] (str "![" (str/join ", " (map emit xs)) "]"))
(defn option [x emit] (if (nil? x) "none" (str "some (" (emit x) ")")))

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
       "    handedFirst := " (option (:handedFirst step) #(fin-vector % rational)) " }"))

(defn emit-rcv [rcv]
  (case (:kind rcv)
    :said (str "some (.said " (:value rcv) ")")
    :nothing "some .nothing"
    (throw (ex-info "fixture has unsupported received form" {:rcv rcv}))))

(defn emit-log [log]
  (str "{ logA := " (fin-vector (:logA log) #(fin-vector % rational))
       ", logC := " (fin-vector (:logC log) #(fin-vector % rational))
       ", logPred := " (fin-vector (:logPred log) #(fin-vector % (fn [row] (fin-vector row rational)))) " }"))

(defn emit-whole-counts [whole]
  (str "some { aBefore := " (fin-vector (:aBefore whole) #(fin-vector % rational))
       ", aAfter := " (fin-vector (:aAfter whole) #(fin-vector % rational))
       ", cBefore := " (fin-vector (:cBefore whole) rational)
       ", cAfter := " (fin-vector (:cAfter whole) rational) " }"))

(defn emit-record [[nP nS nO nU H] name record real-learning?]
  (let [steps (:step record)]
    (str "def " name " : QTrialRecord " nP " " nS " " nO " " nU " " H " :=\n"
         "{ stop := " (:stop record) "\n"
         "  step := " (fin-vector steps #(str "(some\n" (emit-step %) ")")) "\n"
         "  rcv := " (fin-vector (:rcv record) emit-rcv) "\n"
         "  logs := " (fin-vector (:logs record) emit-log) "\n"
         "  smoothed := " (fin-vector (:smoothed record) #(option % (fn [v] (fin-vector v rational)))) "\n"
         "  etaA := " (rational (if real-learning? (:etaA record) 0))
         ", etaC := " (rational (if real-learning? (:etaC record) 0))
         ", etaE := " (rational (if real-learning? (:etaE record) 0)) "\n"
         "  omegaA := " (rational (if real-learning? (:omegaA record) 0))
         ", omegaC := " (rational (if real-learning? (:omegaC record) 0))
         ", omegaD := " (rational (if real-learning? (:omegaD record) 0))
         ", omegaE := " (rational (if real-learning? (:omegaE record) 0)) "\n"
         "  testValue := " (fin-vector (:testValue record) #(option % rational)) "\n"
         "  testBound := " (rational (:testBound record)) "\n"
         "  wholeCounts := " (if real-learning? (emit-whole-counts (:wholeCounts record)) "none") "\n"
         "  dBefore := " (fin-vector (if real-learning? (:dBefore record) [0 0]) rational)
         ", dAfter := " (fin-vector (if real-learning? (:dAfter record) [0 0]) rational) "\n"
         "  eBefore := " (fin-vector (if real-learning? (:eBefore record) [0 0 0 0]) rational)
         ", eAfter := " (fin-vector (if real-learning? (:eAfter record) [0 0 0 0]) rational) "\n"
         "  dHanded := " (if real-learning? (option (:dHanded record) #(fin-vector % rational)) "none") " }\n\n")))
