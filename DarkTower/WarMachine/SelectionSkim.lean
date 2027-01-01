import DarkTower.WarMachine.SelectionRunRecord
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
One provisional question. The reader skims the title, status, obligations
and open work, sees any saved failure reason and cites passages for a second
seat to judge. The click will save even an inconclusive answer.

The two informative answers use SelectionFeasibility's fill instrument.
Part and all have identical likelihoods, so their ratio is unchanged.
The score averages the best scores *after* the answers. There is no charge
for either seat yet. Giraffe's rank breaks ties only between readings.
-/
namespace DarkTower.WarMachine.SelectionSkim
open SelectionFeasibility SelectionLumped SelectionSurvivors CTauClassPreference CascadeEFE
open DarkTower.AIF.SlowUpdate
open LifecycleTurn (ObservationValue)
open R20Step (Target)
open scoped Classical
noncomputable section

def question := (SelectionGOverCascades.SelectionPattern.onlyWhatCanStartNow,
  "is there an open, useful part of this mission that can be started now without a person?")

inductive Answer where | yes | no | cannotTell
  deriving DecidableEq

def observe : Answer → List ObservationValue
  | .yes => [.passingWitness]
  | .no => [.recordedMismatch]
  | .cannotTell => []

def r (p : ℝ) := 1/10 + 8/10*p
def after (p : ℝ) : Answer → ℝ
  | .yes => 9*p/(1+8*p)
  | .no => p/(9-8*p)
  | .cannotTell => p

theorem yesRate (os : List ObservationValue) :
    ∑ s, (belief os).p s * likelihood s .passingWitness = r (chance (belief os)) := by
  have h := (belief os).sum_one
  simp [states] at h
  simp (disch := decide) [states,likelihood,LifecycleTurn.instrumentLikelihood,
    LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.instrument,r,chance]
  linarith

theorem ratio (os : List ObservationValue) : (belief os).p .part = (belief os).p .all := by
  have h : lik channel os .part = lik channel os .all := by
    induction os with
    | nil => rfl
    | cons o os ih => exact congrArg (channel.mass .part o * ·) ih
  simp only [belief,update,post,h]
  rfl

theorem total (p : Chance) : r p.val * after p.val .yes + (1-r p.val) * after p.val .no = p.val := by
  have h : 0 ≤ p.val ∧ p.val ≤ 1 := p.property
  have a : 1+8*p.val ≠ 0 := by linarith
  have b : 9-8*p.val ≠ 0 := by linarith
  rw [show r p.val = (1+8*p.val)/10 by unfold r; ring, after, after,
    show 1 - (1+8*p.val)/10 = (9-8*p.val)/10 by ring]
  rw [div_mul_div_comm,div_mul_div_comm,mul_comm (1+8*p.val) (9*p.val),
    mul_comm (9-8*p.val) p.val,mul_div_mul_right _ _ a,mul_div_mul_right _ _ b]
  ring

def move (p : Chance) (a : Answer) : Chance := ⟨after p.val a, by
  have h : 0 ≤ p.val ∧ p.val ≤ 1 := p.property
  cases a with
  | cannotTell => exact h
  | yes =>
    have d : 0 < 1+8*p.val := by linarith
    exact ⟨div_nonneg (by linarith) d.le, (div_le_one d).mpr (by linarith)⟩
  | no =>
    have d : 0 < 9-8*p.val := by linarith
    exact ⟨div_nonneg h.1 d.le, (div_le_one d).mpr (by linarith)⟩⟩

-- SelectionFeasibility.change is above the click. Use the same finite update here.
private theorem updateChance (os : List ObservationValue) (o : ObservationValue) :
    chance (belief (o :: os)) =
      let p := chance (belief os)
      let a := channel.mass .part o
      let b := channel.mass .nothing o
      p * a / (p * a + (1-p)*b) := by
  let x := prior.p .part * lik channel os .part + prior.p .all * lik channel os .all
  let y := prior.p .nothing * lik channel os .nothing
  have h : evid prior.p channel os = y + x := by simp [evid,states,x,y]
  have z : y + x ≠ 0 := h ▸ (evidence os).ne'
  have same : channel.mass .all o = channel.mass .part o := rfl
  have h' : evid prior.p channel (o :: os) = y * channel.mass .nothing o + x * channel.mass .part o := by
    simp [evid,states,x,y,lik,same]
    ring
  dsimp only
  unfold chance
  simp only [belief,update,post,h,h',lik,List.map_cons,List.prod_cons,same]
  rw [← add_div,← add_div]
  change (prior.p .part * (channel.mass .part o * lik channel os .part) +
      prior.p .all * (channel.mass .part o * lik channel os .all)) / _ =
    x / (y + x) * _ / (x / (y+x) * _ + (1 - x / (y+x))*_)
  rw [show prior.p .part * (channel.mass .part o * lik channel os .part) +
      prior.p .all * (channel.mass .part o * lik channel os .all) = x * channel.mass .part o by
    unfold x; ring]
  field_simp
  ring

theorem readChance (os : List ObservationValue) (a : Answer) :
    chance (belief (observe a ++ os)) = after (chance (belief os)) a := by
  cases a with
  | cannotTell => rfl
  | yes | no =>
    rw [observe,List.cons_append,List.nil_append,updateChance]
    simp (disch := decide) [after,channel,finiteKernel,likelihood,
      LifecycleTurn.instrumentLikelihood,LifecycleFirstStep.Defaults.provisional,
      LifecycleTurn.Examples.instrument]
    apply (div_eq_div_iff (by linarith [bounds (belief os)]) (by linarith [bounds (belief os)])).mpr
    ring

theorem readings :
    r (2/3) = 19/30 ∧ after (2/3) .yes = 18/19 ∧ after (2/3) .no = 2/11 ∧
    r (2/11) = 27/110 ∧ after (2/11) .yes = 2/3 ∧ after (2/11) .no = 2/83 ∧
    r (18/19) = 163/190 ∧ after (18/19) .yes = 162/163 ∧ after (18/19) .no = 2/3 := by
  norm_num [r,after]

abbrev Chances := Target → Chance
def step (p : Chances) (t : Target) (a : Answer) : Chances :=
  fun x => if x = t then move (p x) a else p x

theorem silent (p : Chances) (t : Target) : step p t .cannotTell = p := by
  funext x
  simp [step,show move (p x) .cannotTell = p x from rfl]

variable {n : ℕ} {B : Type} (m : SelectionCascadeTrial.Menu n B)

def target (i : I m) := ((pairs m).get i).2
/-- As in SelectionLumped, use value on a scored menu. Skimming follows
the refusal checks, on an admitted expanded menu with the live preference.
See scored for the equality at every index, including repeated targets. -/
def cost (p : Chances) (i : I m) := value (evaluate m.C (label m i) (p (target m i)).val)

theorem admissibleFor (hc : ∀ d, 0 < (m.C 0).mass () d) (p q : ℝ) (e : EndingClass) (b : Bool) (n : ℕ) :
    score m.C p q e b n = some (.ok ((∑ d, klTerm (forecast p q e b d) ((m.C 0).mass () d)) - n * (1/4:ℝ))) := by
  simp only [score,evaluate,termsOf,Option.map_some,assess,if_pos (show ∀ d, forecast p q e b d ≠ 0 →
    0 < (m.C 0).mass () d from fun d _ => hc d)]

theorem scored (p : Chances) (i : I m) (hc : ∀ d, 0 < (m.C 0).mass () d)
    (ok : SelectionCascadeTrial.Admitted (expand m)) :
    SelectionCascadeTrial.score (expand {m with feasible := p}) i = some (.ok (cost m p i)) := by
  rw [scoredBy]
  change evaluate m.C (label m i) (p (target m i)).val = _
  unfold cost
  cases h : label m i with
  | none =>
    obtain ⟨g,hg⟩ := ok i
    rw [scoredBy,h] at hg
    contradiction
  | some k =>
    obtain ⟨q,e,b,n⟩ := k
    rw [← score,admissibleFor m hc]
    rfl

theorem other (p : Chances) (t : Target) (a : Answer) (i : I m) (h : target m i ≠ t) :
    step p t a (target m i) = p (target m i) ∧ cost m (step p t a) i = cost m p i := by
  simp [step,h,cost]

def stopAt := -Real.log ((m.C 0).mass () .notYetEvaluated)

theorem stopAgrees (h : ∀ d, 0 < (m.C 0).mass () d) :
    SelectionLiveInputs.stopScore m.facts 1 m.C = .ok (stopAt m) := by
  rw [SelectionLiveInputs.stopOne,if_pos (h _)]
  rfl

theorem stopInitial (hc : m.C = preference) : stopAt m = stop := by
  apply Except.ok.inj
  rw [← stopAgrees m (by rw [hc]; exact massPos),hc]
  exact (stops m.facts).1

def best {ι : Type} [Fintype ι] (f : ι → ℝ) (z : ℝ := stop) :=
  (insert z (Finset.univ.image f)).min' (by simp)

theorem bestLe {ι : Type} [Fintype ι] (f : ι → ℝ) (i : Option ι) (z : ℝ := stop) :
    best f z ≤ i.elim z f := by
  apply Finset.min'_le
  cases i <;> simp

def price (p : Chances) (t : Target) :=
  r (p t).val * best (cost m (step p t .yes)) (stopAt m) + (1-r (p t).val) * best (cost m (step p t .no)) (stopAt m)

private theorem convexTerm (x y w c : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hw : 0 ≤ w) (hw' : 0 ≤ 1-w) (hc : 0 < c) :
    klTerm (w*x + (1-w)*y) c ≤ w*klTerm x c + (1-w)*klTerm y c := by
  have h := Real.convexOn_mul_log.2 (show x ∈ Set.Ici (0:ℝ) from hx)
    (show y ∈ Set.Ici (0:ℝ) from hy) hw hw' (by ring)
  simp only [smul_eq_mul] at h
  rw [klTerm_expand (add_nonneg (mul_nonneg hw hx) (mul_nonneg hw' hy)) (fun _ => hc),
    klTerm_expand hx (fun _ => hc),klTerm_expand hy (fun _ => hc)]
  linarith

private theorem convexScore (hc : ∀ d, 0 < (m.C 0).mass () d) (p : Chance) (q : ℝ) (hq : 0 ≤ q ∧ q ≤ 1)
    (e : EndingClass) (b : Bool) (n : ℕ) :
    value (score m.C p.val q e b n) ≤
      r p.val * value (score m.C (after p.val .yes) q e b n) +
      (1-r p.val) * value (score m.C (after p.val .no) q e b n) := by
  have hp : 0 ≤ p.val ∧ p.val ≤ 1 := p.property
  have w : 0 ≤ r p.val := by unfold r; linarith
  have w' : 0 ≤ 1-r p.val := by unfold r; linarith
  have h := Finset.sum_le_sum (s := Finset.univ) fun d _ =>
    convexTerm _ _ _ _ (forecastNonneg (move p .yes).property hq e b d)
      (forecastNonneg (move p .no).property hq e b d) w w' (hc d)
  have law (d : EndingClass) : r p.val * forecast (move p .yes).val q e b d +
      (1-r p.val) * forecast (move p .no).val q e b d = forecast p.val q e b d := by
    have ht := total p
    change r p.val * forecast (after p.val .yes) q e b d +
      (1-r p.val) * forecast (after p.val .no) q e b d = _
    unfold forecast mix
    split_ifs
    · linear_combination (predictMass q e b d - 1) * ht
    · linear_combination predictMass q e b d * ht
  simp only [law,Finset.sum_add_distrib,← Finset.mul_sum] at h
  simp only [admissibleFor m hc,value,Option.bind_some,Except.toOption,Option.getD_some]
  change _ ≤ r p.val * ((∑ d, klTerm (forecast (move p .yes).val q e b d) ((m.C 0).mass () d)) - _) +
    (1-r p.val) * ((∑ d, klTerm (forecast (move p .no).val q e b d) ((m.C 0).mass () d)) - _)
  linarith

theorem noGain (p : Chances) (t : Target) (hc : ∀ d, 0 < (m.C 0).mass () d) (i : Option (I m))
    (same : ∀ a : Answer, a ≠ .cannotTell →
      best (cost m (step p t a)) (stopAt m) = i.elim (stopAt m) (cost m (step p t a))) :
    best (cost m p) (stopAt m) ≤ price m p t := by
  have hp := (p t).property
  have h := bestLe (cost m p) i (stopAt m)
  rw [price,same .yes (by decide),same .no (by decide)]
  cases i with
  | none => dsimp at h ⊢; linarith
  | some i =>
    dsimp at h ⊢
    apply h.trans
    by_cases hit : target m i = t
    · simp only [cost,step,hit,if_true]
      have valid : ∀ k, label m i = some k → 0 ≤ k.1 ∧ k.1 ≤ 1 := by
        intro k hk
        simp only [label] at hk
        cases e : m.link (target m i) with
        | none =>
          simp [target] at e
          simp [e,shape] at hk
          rw [← hk]
          exact ⟨zero_le_one,le_rfl⟩
        | some l =>
          simp [target] at e
          cases v : m.reading l with
          | none => simp [e,v] at hk
          | some b =>
            simp [e,v,shape] at hk
            rw [← hk]
            exact SelectionR1.belowMass_mem b
      cases h' : label m i with
      | none => simp [evaluate,termsOf,assess,value]
      | some k =>
        obtain ⟨q,e,b,n⟩ := k
        exact convexScore m hc (p t) q (valid _ h') e b n
    · rw [(other m p t .yes i hit).2,(other m p t .no i hit).2]
      exact le_of_eq (by ring)

/-- One target number stands for one pinned mission in this fixed field.
The saved key is its stable id, this question and the content hash. -/
def key (x : SelectionMissionField.Row String) (pin : LiveField.SourcePin) :=
  (x.id, question, pin.sha256)

def available (a : SelectionRunRecord.Account) (seen : Set (String ×
    (SelectionGOverCascades.SelectionPattern × String) × String)) :=
  (Finset.univ.image (target m)).filter fun t =>
    ∃ x pin, SelectionMissionField.atTarget (SelectionBenefitUnrealised.intake a) t = some x ∧
      x.pin = some pin ∧ key x pin ∉ seen

def lowest (s : Finset Target) (f : Target → ℝ) :=
  s.filter fun t => ∀ u ∈ s, f t ≤ f u

def bids (p : Chances) (s : Finset Target) :=
  s.filter fun t => price m p t < best (cost m p) (stopAt m)

def leaders (p : Chances) (s : Finset Target) :=
  lowest (bids m p s) (price m p)

def ranked (rank : Target → ℕ) (p : Chances) (s : Finset Target) :=
  (leaders m p s).filter fun t => ∀ u ∈ leaders m p s, rank t ≤ rank u

theorem rankedBest (rank : Target → ℕ) (p : Chances) (s : Finset Target) (t : Target) :
    t ∈ ranked m rank p s ↔ t ∈ s ∧ price m p t < best (cost m p) (stopAt m) ∧
      (∀ u ∈ s, price m p t ≤ price m p u) ∧
      (∀ u ∈ s, price m p u = price m p t → rank t ≤ rank u) := by
  simp only [ranked,leaders,lowest,bids,Finset.mem_filter]
  constructor
  · rintro ⟨⟨⟨ht,lt⟩,lo⟩,hi⟩
    have low (u) (hu : u ∈ s) : price m p t ≤ price m p u := by
      by_cases h : price m p u < best (cost m p) (stopAt m)
      · exact lo u ⟨hu,h⟩
      · exact lt.le.trans (le_of_not_gt h)
    refine ⟨ht,lt,low,fun u hu eq => hi u ⟨⟨hu,eq ▸ lt⟩,?_⟩⟩
    rw [eq]
    exact fun v hv => low v hv.1
  · rintro ⟨ht,lt,lo,hi⟩
    exact ⟨⟨⟨ht,lt⟩,fun u hu => lo u hu.1⟩,fun u hu =>
      hi u hu.1.1 (le_antisymm (hu.2 t ⟨ht,lt⟩) (lo u hu.1.1))⟩

theorem noneBetter (rank : Target → ℕ) (p : Chances) (s : Finset Target)
    (h : ranked m rank p s = ∅) : ∀ t ∈ s, best (cost m p) (stopAt m) ≤ price m p t := by
  intro t ht
  by_contra! better
  let f := price m p
  have ne : (s.image f).Nonempty := ⟨_,Finset.mem_image_of_mem f ht⟩
  obtain ⟨u,hu,low⟩ := Finset.mem_image.mp (Finset.min'_mem _ ne)
  have least (v) (hv : v ∈ s) : f u ≤ f v :=
    low.trans_le (Finset.min'_le _ _ (Finset.mem_image_of_mem f hv))
  let pool := s.filter fun v => f v = f u
  have ne' : (pool.image rank).Nonempty := ⟨_,Finset.mem_image_of_mem rank
    (Finset.mem_filter.mpr ⟨hu,rfl⟩)⟩
  obtain ⟨v,hv,first⟩ := Finset.mem_image.mp (Finset.min'_mem _ ne')
  obtain ⟨hv,eq⟩ := Finset.mem_filter.mp hv
  have win : v ∈ ranked m rank p s := (rankedBest m rank p s v).mpr
    ⟨hv,eq.trans_lt ((least t ht).trans_lt better),fun x hx => eq.trans_le (least x hx),fun x hx e =>
      first.trans_le (Finset.min'_le _ _ (Finset.mem_image_of_mem rank
        (Finset.mem_filter.mpr ⟨hx,e.trans eq⟩)))⟩
  simp [h] at win

inductive End where
  | choose
  | tie (missions : Finset Target)

structure Reading where
  mission : Target
  answer : Answer
  tied : Finset Target
  rank : Target → ℕ

structure Result where
  final : Chances
  history : List Reading
  ending : End

def Result.count (x : Result) := x.history.length

/-- At choose, pass the updated chances back to the existing decision.
At tie, neither ask nor choose. Only a singleton can trigger a question. -/
def drive (rank : Target → ℕ) (reply : Target → Answer) (p : Chances) (s : Finset Target) :
    Result :=
  let w := ranked m rank p s
  if h : ∃ t ∈ s, w = {t} then
    let t := h.choose
    let a := reply t
    let rest := drive rank reply (step p t a) (s.erase t)
    {rest with history := ⟨t,a,leaders m p s,rank⟩ :: rest.history}
  else ⟨p,[],if w = ∅ then .choose else .tie w⟩
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem h.choose_spec.1

theorem bounded (rank : Target → ℕ) (reply : Target → Answer) (p : Chances) (s : Finset Target) :
    let x := drive m rank reply p s
    (x.history.map Reading.mission).Nodup ∧ (∀ t ∈ x.history.map Reading.mission, t ∈ s) ∧
      x.count ≤ s.card := by
  rw [drive]
  dsimp only
  split
  · rename_i h
    let t := h.choose
    have ht : t ∈ s := h.choose_spec.1
    have ih := bounded rank reply (step p t (reply t)) (s.erase t)
    simp only [Result.count,List.map_cons,List.nodup_cons,List.mem_cons,List.length_cons]
    refine ⟨⟨fun e => (Finset.mem_erase.mp (ih.2.1 t e)).1 rfl,ih.1⟩,?_,?_⟩
    · rintro u (rfl | hu)
      · exact ht
      · exact (Finset.mem_erase.mp (ih.2.1 u hu)).2
    · exact (Nat.succ_le_succ ih.2.2).trans (Finset.card_erase_lt_of_mem ht)
  · simp [Result.count]
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem ht

open SelectionRunRecord (Raw Account menu dispose reorderedMenu)
/-- Supply the disposed account, with decoding and scoring successful.
The field and pins are fixed during the loop. A moved file with the same
content has the same key. A changed hash reopens the question, not the prior. -/
def skim (raw : Raw) (a : Account) (seen : Set (String ×
    (SelectionGOverCascades.SelectionPattern × String) × String)) (reply : Target → Answer) :=
  let m := menu raw a
  drive m (SelectionMissionField.rankKey (SelectionBenefitUnrealised.intake a)) reply m.feasible
    (available m a seen)

/-- The existing decision still handles stop, the budget and ties in work.
A reading tie never reaches it. -/
def handoff (raw : Raw) (a : Account) (x : Result) :=
  match x.ending with
  | .tie _ => none
  | .choose => some (SelectionLumped.run {menu raw a with feasible := x.final}
      (SelectionRunRecord.code a) raw.β raw.draw raw.budget)

theorem twoBound (rank : Target → ℕ) (reply : Target → Answer) (p : Chances) (t u : Target) :
    (drive m rank reply p {t,u}).count ≤ 2 :=
  (bounded m rank reply p {t,u}).2.2.trans (by
    by_cases h : t = u <;> simp [h])

theorem reordered (raw : Raw) (a : Account) (rs : List (SelectionMissionField.Row String))
    (h : raw.roster.Perm rs) (ha : dispose raw = .ok a) (seen) (reply) :
    skim {raw with roster := rs} a seen reply = skim raw a seen reply := by
  unfold skim
  rw [(reorderedMenu raw a rs h ha).1]

namespace Example

/-- All these picks can begin and have two firings. -/
def U (p : ℝ) := value (score preference p (5/7) .notYetEvaluated true 2)
def F (p : ℝ) := value (score preference p (3/5) .focused true 2)
def peer := value (score preference (2/3) (3/5) .notYetEvaluated true 2)

private theorem logBound (x u : ℝ) (k : ℤ) (v : ℝ)
    (hx : x = 2^k * ((1+u)/(1-u))) (hu : |u| < 1)
    (hk : |(k:ℝ)| ≤ 6)
    (hv : |k * (0.6931471805:ℝ) + 2 * (∑ i ∈ Finset.range 5, u^(2*i+1)/(2*i+1)) - v| +
      2 * (|u|^11/(1-u^2)) < 0.00000008) :
    |Real.log x - v| < 0.00000009 := by
  have hz : (1+u)/(1-u) ≠ 0 := div_ne_zero (by linarith [(abs_lt.mp hu).1])
    (by linarith [(abs_lt.mp hu).2])
  rw [hx,Real.log_mul (by positivity) hz,Real.log_zpow]
  have h := Real.sum_range_sub_log_div_le hu 5
  have b : |Real.log 2 - 0.6931471805| ≤ 0.000000001 := by
    rw [abs_le]
    constructor <;> linarith [Real.log_two_lt_d9,Real.log_two_gt_d9]
  have d := mul_le_mul hk b (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at d
  rw [abs_le] at d h
  rw [abs_lt]
  have e := le_abs_self ((k:ℝ) * 0.6931471805 + 2 * (∑ i ∈ Finset.range 5, u^(2*i+1)/(2*i+1)) - v)
  have f := neg_le_abs ((k:ℝ) * 0.6931471805 + 2 * (∑ i ∈ Finset.range 5, u^(2*i+1)/(2*i+1)) - v)
  norm_num only [show 2*5+1 = 11 from rfl] at h
  constructor <;> linarith

private theorem estimates :
    |U (2/3) - 1.447402| < 0.000001 ∧ |U (18/19) - 1.151558| < 0.000001 ∧
    |U (2/11) - 2.864063| < 0.000001 ∧ |U (162/163) - 1.200099| < 0.000001 ∧
    |peer - 1.481277| < 0.000001 ∧ |F (2/3) - 0.961564| < 0.000001 ∧
    |F (18/19) - 0.461157| < 0.000001 ∧ |F (2/11) - 2.731562| < 0.000001 ∧
    |stop - 2.005974| < 0.000001 := by
  simp (disch := decide) [U,F,peer,stop,admissible,value,Except.toOption,endings,
    forecast,mix,predictMass,klTerm,mass,scale,nowhere,SelectionBenefitScore.pref,
    CascadeCoApplyG.classKernel,classPreference,terminalPreference]
  norm_num
  have l0 := logBound (223/30) (-17/463) (3) 2.005974390 (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l1 := logBound (223/63) (-29/475) (2) 1.264037045 (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l2 := logBound (446/105) (13/433) (2) 1.446358602 (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l3 := logBound (223/9) (-65/511) (5) 3.209947194 (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l4 := logBound (669/133) (137/1201) (2) 1.615434932 (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l5 := logBound (4014/665) (-653/4667) (3) 1.797756489 (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l6 := logBound (223/57) (-5/451) (2) 1.364120504 (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l7 := logBound (223/231) (-4/227) (0) (-0.035245939) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l8 := logBound (446/385) (61/831) (0) 0.147075618 (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l9 := logBound (669/11) (-35/1373) (6) 4.107888787 (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l10 := logBound (6021/1141) (1457/10585) (2) 1.663348288 (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l11 := logBound (36126/5705) (-4757/40883) (3) 1.845669844 (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l12 := logBound (223/489) (-43/935) (-1) (-0.785190718) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l13 := logBound (223/75) (-77/523) (2) 1.089683658 (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l14 := logBound (446/75) (-77/523) (3) 1.782830838 (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l15 := logBound (223/275) (-26/249) (0) (-0.209599326) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l16 := logBound (6021/5225) (398/5623) (0) 0.141798561 (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l17 := logBound (4014/475) (107/3907) (3) 2.134228725 (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l18 := logBound (669/3025) (-349/5701) (-2) (-1.508882310) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l19 := logBound (446/275) (-26/249) (1) 0.483547854 (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  simp only [abs_lt] at l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19
  refine ⟨ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> linarith only [l1,l2,l3]
  · rw [abs_lt]; constructor <;> linarith only [l4,l5,l6]
  · rw [abs_lt]; constructor <;> linarith only [l7,l8,l9]
  · rw [abs_lt]; constructor <;> linarith only [l10,l11,l12]
  · rw [abs_lt]; constructor <;> linarith only [l13,l14,l3]
  · rw [abs_lt]; constructor <;> linarith only [l15,l14,l3]
  · rw [abs_lt]; constructor <;> linarith only [l16,l17,l6]
  · rw [abs_lt]; constructor <;> linarith only [l18,l19,l9]
  · rw [abs_lt]; constructor <;> linarith only [l0]

def expect (p yes no : ℝ) := r p * yes + (1-r p) * no

/-- Two tied leaders with the next live score available. A no leaves the
peer to be read. Without that next score the peer is worked immediately. -/
theorem examples :
    let a := U (2/3)
    let y := U (18/19)
    let n := U (2/11)
    y < a ∧ a < peer ∧ peer < stop ∧ stop < n ∧
    |expect (2/3) y a - 1.260034| < 0.000002 ∧ expect (2/3) y a < a ∧
    expect (2/3) y y = y ∧
    |expect (2/3) y peer - 1.272455| < 0.000002 ∧ expect (2/3) y peer < a ∧
    0.017 < expect (2/3) y stop - a ∧
    |expect (2/3) (F (18/19)) a - 0.822780| < 0.000002 ∧
    F (18/19) < F (2/3) ∧ F (2/3) < a ∧
    expect (2/3) (F (18/19)) a < F (2/3) ∧
    stop < F (2/11) ∧ expect (2/11) (F (2/3)) stop < stop ∧
    y < U (162/163) := by
  obtain ⟨a,y,n,z,b,f,g,u,s⟩ := estimates
  simp only [abs_lt] at a y n z b f g u s
  dsimp only [expect,r]
  refine ⟨?_,?_,?_,?_,?_,?_,by ring,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | rw [abs_lt]; constructor <;> linarith | linarith

/-- The first mission wins on yes and loses on no. The probability of
choosing the first skimmed mission is the probability of that yes. -/
theorem firstChosen : r (2/3) = 19/30 ∧
    U (after (2/3) .yes) < U (2/3) ∧ U (2/3) < U (after (2/3) .no) := by
  rw [readings.2.1,readings.2.2.1]
  exact ⟨readings.1,examples.1,examples.2.1.trans
    (examples.2.2.1.trans examples.2.2.2.1)⟩

/-- The extra competitor is a live alternative, not a reading cost.
With only the tied pair and stop the other mission wins immediately after
a no. With the next live score in play, the peer's question also wins. -/
theorem next :
    let a := U (2/3)
    let y := U (18/19)
    let n := U (2/11)
    let s := U (162/163)
    expect (2/3) (min y a) (min n a) < a ∧
    expect (2/3) (min y y) (min n y) = y ∧
    expect (2/3) (min y stop) (min n stop) > a ∧
    expect (2/3) (min y peer) (min n peer) < a ∧
    y < s := by
  obtain ⟨ya,ab,bs,sn,_,better,same,_,again,lone,_,_,_,_,_,_,worse⟩ := examples
  dsimp only
  rw [min_eq_left ya.le,min_eq_right (ab.trans (bs.trans sn)).le,min_self,
    min_eq_right (ya.trans (ab.trans (bs.trans sn))).le,
    min_eq_left (ya.trans (ab.trans bs)).le,min_eq_right sn.le,
    min_eq_left (ya.trans ab).le,min_eq_right (bs.trans sn).le]
  exact ⟨better,same,by linarith,again,worse⟩

end Example
end
end DarkTower.WarMachine.SelectionSkim
