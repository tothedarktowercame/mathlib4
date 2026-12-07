import Mathlib.Data.List.MinMax
import Mathlib.Tactic

/-!
# Engineering shared-budget arbiter for R11

This is an engineering invariant with no literature derivation. The searched
active-inference literature discusses multi-agent coordination and joint
action, but does not state the finite shared-budget allocation rule implemented
by `futon2.aif.hierarchical-budget/arbitrate`.

The sole source is the catalogue paragraph R11: “When several active-inference
agents act on shared state, a coordination layer makes their actions compose:
shared consumables are conserved at every level and conflicts are resolved
explicitly.”

The Clojure tree is flattened here without loss into nodes and proposals whose
`path` lists the leaf and every ancestor charged by that proposal. Candidate
portfolios are exhaustive, not greedy. They are ordered lexically by proposal
id before `List.argmax`; its key maximises utility and then minimises cost, so
the first equal-key portfolio implements the Clojure lexical tie rule.
-/

namespace DarkTower.WarMachine.EngineeringBudgetArbiter

/-- A parsed field retains the observed validity bit. `valid = false` covers
the Clojure missing, nonnumeric, and nonfinite cases; its payload is never used
when invalid. -/
structure Parsed (α : Type) where
  valid : Bool
  value : α
  deriving DecidableEq, Repr

/-- One hierarchy node after flattening. `selectionLimit = some 1` is the only
supplied leaf limit accepted by `leaf-frontier`; `none` is unrestricted. -/
structure BudgetNode where
  id : Parsed Nat
  budget : Parsed ℚ
  selectionLimit : Option Nat := none
  deriving DecidableEq, Repr

/-- A proposal and the complete leaf-to-root budget path charged for it. -/
structure Proposal where
  id : Parsed Nat
  /-- Rank of the Clojure `pr-str` of `id` among this input's proposal ids,
  used only for deterministic tie order. -/
  lexicalKey : Nat
  cost : Parsed ℚ
  utility : Parsed ℚ
  owner : Nat
  path : List Nat
  deriving DecidableEq, Repr

/-- The two Clojure shape observations not recoverable from a flattened list. -/
structure HierarchyInput where
  nodes : List BudgetNode
  proposals : List Proposal
  exactlyOneChildrenOrProposals : Bool
  deriving DecidableEq, Repr

/-- Every refusal issued by validation in `hierarchical-budget.clj`. The
numeric refusals include absent, nonnumeric, nonfinite, and negative values. -/
inductive Refusal where
  | missingNodeId
  | invalidBudget
  | invalidNodeShape
  | invalidSelectionLimit
  | missingProposalId
  | invalidProposalCost
  | invalidProposalUtility
  | duplicateNodeId
  | duplicateProposalId
  deriving DecidableEq, Repr

private def first? (p : α → Bool) : List α → Option α
  | [] => none
  | x :: xs => if p x then some x else first? p xs

private def duplicate? [DecidableEq α] : List α → Bool
  | [] => false
  | x :: xs => decide (x ∈ xs) || duplicate? xs

/-- Validation follows the Clojure refusal classes. Exact rationals are always
finite, so `Parsed.valid = false` also stands for nonnumeric/nonfinite input. -/
def validate (i : HierarchyInput) : Option Refusal :=
  if (i.nodes.any fun n => !n.id.valid) then some .missingNodeId
  else if (i.nodes.any fun n => !n.budget.valid || n.budget.value < 0) then some .invalidBudget
  else if !i.exactlyOneChildrenOrProposals then some .invalidNodeShape
  else if (i.nodes.any fun n => match n.selectionLimit with
      | none => false | some k => k != 1) then some .invalidSelectionLimit
  else if (i.proposals.any fun p => !p.id.valid) then some .missingProposalId
  else if (i.proposals.any fun p => !p.cost.valid || p.cost.value < 0) then some .invalidProposalCost
  else if (i.proposals.any fun p => !p.utility.valid) then some .invalidProposalUtility
  else if duplicate? (i.nodes.map fun n => n.id.value) then some .duplicateNodeId
  else if duplicate? (i.proposals.map fun p => p.id.value) then some .duplicateProposalId
  else none

def totalCost (ps : List Proposal) : ℚ := (ps.map fun p => p.cost.value).sum
def totalUtility (ps : List Proposal) : ℚ := (ps.map fun p => p.utility.value).sum
def usageAt (ps : List Proposal) (nodeId : Nat) : ℚ :=
  ((ps.filter fun p => nodeId ∈ p.path).map fun p => p.cost.value).sum

/-- Exact rational form of the Clojure `epsilon = 1.0e-9`. -/
def epsilon : ℚ := 1 / 1000000000

def withinNodeBudget (ps : List Proposal) (n : BudgetNode) : Bool :=
  usageAt ps n.id.value ≤ n.budget.value + epsilon

def respectsSelectionLimit (ps : List Proposal) (n : BudgetNode) : Bool :=
  match n.selectionLimit with
  | none => true
  | some k => (ps.filter fun p => p.owner = n.id.value).length ≤ k

/-- Feasibility charges every selected proposal at every node in its path and
enforces the optional leaf selection limit. -/
def feasible (i : HierarchyInput) (ps : List Proposal) : Bool :=
  (i.nodes.all fun n => withinNodeBudget ps n && respectsSelectionLimit ps n) &&
    ps.Nodup

private def insertBy (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insertBy le x ys

private def sortBy (le : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insertBy le x (sortBy le xs)

private theorem mem_insertBy (le : α → α → Bool) (x z : α) (xs : List α) :
    z ∈ insertBy le x xs ↔ z = x ∨ z ∈ xs := by
  induction xs with
  | nil => simp [insertBy]
  | cons y ys ih =>
      simp [insertBy]
      aesop

private theorem mem_sortBy (le : α → α → Bool) (z : α) (xs : List α) :
    z ∈ sortBy le xs ↔ z ∈ xs := by
  induction xs with
  | nil => simp [sortBy]
  | cons x xs ih => simp [sortBy, mem_insertBy, ih]

private def proposalIds (ps : List Proposal) : List Nat :=
  sortBy (fun a b => decide (a ≤ b)) (ps.map fun p => p.lexicalKey)

private def lexLE : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
      if a < b then true else if b < a then false else lexLE as bs

private def lexicalPortfolioLE (a b : List Proposal) : Bool :=
  lexLE (proposalIds a) (proposalIds b)

private def portfolioOrderLE (a b : List Proposal) : Bool :=
  if totalCost a < totalCost b then true
  else if totalCost b < totalCost a then false
  else lexicalPortfolioLE a b

/-- Exhaustive feasible portfolios, lexically ordered for deterministic replay.
The input is a list only to retain the finite proposal field; input order does
not determine the tie result. -/
def feasiblePortfolios (i : HierarchyInput) : List (List Proposal) :=
  sortBy portfolioOrderLE (i.proposals.sublists.filter (feasible i))

def winner (i : HierarchyInput) : Option (List Proposal) :=
  (feasiblePortfolios i).argmax totalUtility

structure Arbitration where
  selected : List Proposal
  totalCost : ℚ
  totalUtility : ℚ
  nodeUsage : List (Nat × ℚ)
  deriving DecidableEq, Repr

def resultOf (i : HierarchyInput) (ps : List Proposal) : Arbitration :=
  { selected := ps
    totalCost := totalCost ps
    totalUtility := totalUtility ps
    nodeUsage := i.nodes.map fun n => (n.id.value, usageAt ps n.id.value) }

def arbitrate (i : HierarchyInput) : Except Refusal Arbitration :=
  match validate i with
  | some refusal => .error refusal
  | none => match winner i with
    | some ps => .ok (resultOf i ps)
    | none => .ok (resultOf i [])

theorem winner_mem_feasiblePortfolios {i : HierarchyInput} {ps : List Proposal}
    (h : winner i = some ps) : ps ∈ feasiblePortfolios i := by
  exact List.argmax_mem (by simpa [winner] using h)

theorem winner_is_feasible {i : HierarchyInput} {ps : List Proposal}
    (h : winner i = some ps) : feasible i ps = true := by
  have hm := winner_mem_feasiblePortfolios h
  have hm' : ps ∈ i.proposals.sublists.filter (feasible i) := by
    exact (mem_sortBy portfolioOrderLE ps _).mp (by simpa [feasiblePortfolios] using hm)
  exact (List.mem_filter.mp hm').2

/-- Every selected portfolio is within every level's budget and respects every
supplied leaf selection limit. -/
theorem winner_within_every_budget {i : HierarchyInput} {ps : List Proposal}
    (h : winner i = some ps) (n : BudgetNode) (hn : n ∈ i.nodes) :
    withinNodeBudget ps n = true ∧ respectsSelectionLimit ps n = true := by
  have hf := winner_is_feasible h
  simp [feasible, List.all_eq_true] at hf
  exact hf.1 n hn

/-- The chosen portfolio has at least the utility of every feasible portfolio;
the Clojure arbiter is exact, not greedy. -/
theorem winner_maximises_utility {i : HierarchyInput} {chosen other : List Proposal}
    (hw : winner i = some chosen) (ho : other ∈ feasiblePortfolios i) :
    totalUtility other ≤ totalUtility chosen := by
  have hle := List.le_of_mem_argmax ho (by simpa [winner] using hw)
  exact hle

/-! ## Root-9 fixture from `hierarchical_budget_test.clj` -/

private def good (x : α) : Parsed α := ⟨true, x⟩
private def node (id : Nat) (budget : ℚ) : BudgetNode := ⟨good id, good budget, none⟩
private def proposal (id owner key : Nat) (cost utility : ℚ)
    (path : List Nat) : Proposal :=
  ⟨good id, key, good cost, good utility, owner, path⟩

def rootNine : HierarchyInput :=
  { nodes := [⟨good 10, good 9, none⟩, node 20 6, node 30 6]
    proposals :=
      [proposal 1 20 1 3 7 [20, 10], proposal 2 20 2 6 10 [20, 10],
       proposal 3 30 3 3 6 [30, 10], proposal 4 30 4 6 9 [30, 10]]
    exactlyOneChildrenOrProposals := true }

/-- The Clojure call is `arbitrate contested-hierarchy`: ids 1 and 4 stand
for `:a-compact` and `:b-expensive`. -/
theorem root_nine_two_agent_result :
    arbitrate rootNine = .ok
      { selected := [rootNine.proposals[0], rootNine.proposals[3]]
        totalCost := 9
        totalUtility := 16
        nodeUsage := [(10, 9), (20, 3), (30, 6)] } := by
  norm_num [arbitrate, validate, rootNine, winner, feasiblePortfolios,
    portfolioOrderLE, lexicalPortfolioLE, lexLE, proposalIds, feasible, withinNodeBudget,
    respectsSelectionLimit, usageAt, epsilon, totalCost, totalUtility, resultOf, duplicate?,
    node, proposal, good, sortBy, insertBy, List.sublists,
    List.argmax, List.argAux]

/-! ## One named instance per refusal kind -/

theorem refuses_missing_node_id :
    validate { rootNine with nodes := [{ (rootNine.nodes[0]) with id.valid := false }] } =
      some .missingNodeId := by decide

theorem refuses_invalid_budget :
    validate { rootNine with nodes := [{ (rootNine.nodes[0]) with budget.value := -1 }] } =
      some .invalidBudget := by decide

theorem refuses_invalid_node_shape :
    validate { rootNine with exactlyOneChildrenOrProposals := false } =
      some .invalidNodeShape := by decide

theorem refuses_invalid_selection_limit :
    validate { rootNine with nodes := [{ (rootNine.nodes[0]) with selectionLimit := some 2 }] } =
      some .invalidSelectionLimit := by decide

theorem refuses_missing_proposal_id :
    validate { rootNine with proposals := [{ (rootNine.proposals[0]) with id.valid := false }] } =
      some .missingProposalId := by decide

theorem refuses_invalid_proposal_cost :
    validate { rootNine with proposals := [{ (rootNine.proposals[0]) with cost.value := -1 }] } =
      some .invalidProposalCost := by decide

theorem refuses_invalid_proposal_utility :
    validate { rootNine with proposals := [{ (rootNine.proposals[0]) with utility.valid := false }] } =
      some .invalidProposalUtility := by decide

theorem refuses_duplicate_node_id :
    validate { rootNine with nodes := [rootNine.nodes[0], rootNine.nodes[0]] } =
      some .duplicateNodeId := by decide

theorem refuses_duplicate_proposal_id :
    validate { rootNine with proposals := [rootNine.proposals[0], rootNine.proposals[0]] } =
      some .duplicateProposalId := by decide

/-! ## Tie, nesting, and selection-limit instances -/

macro "compute_arbiter" : tactic =>
  `(tactic| norm_num [arbitrate, validate, winner, feasiblePortfolios,
    portfolioOrderLE, lexicalPortfolioLE, lexLE, proposalIds, feasible,
    withinNodeBudget, respectsSelectionLimit, usageAt, epsilon, totalCost,
    totalUtility, resultOf, duplicate?, node, proposal, good, sortBy, insertBy,
    List.sublists, List.argmax, List.argAux])

/-- Clojure case (a): equal utility, unequal cost; the cheaper proposal wins. -/
def equalUtilityDifferentCost : HierarchyInput :=
  { nodes := [⟨good 10, good 10, some 1⟩]
    proposals :=
      [proposal 1 10 2 5 7 [10], proposal 2 10 1 3 7 [10]]
    exactlyOneChildrenOrProposals := true }

theorem equal_utility_cheaper_wins :
    arbitrate equalUtilityDifferentCost = .ok
      { selected := [equalUtilityDifferentCost.proposals[1]]
        totalCost := 3
        totalUtility := 7
        nodeUsage := [(10, 3)] } := by
  unfold equalUtilityDifferentCost
  compute_arbiter

/-- Clojure case (b): equal utility and cost in one leaf; `:alpha` has lexical
rank 1 and `:zeta` rank 2. -/
def oneLeafLexicalTie : HierarchyInput :=
  { nodes := [⟨good 10, good 10, some 1⟩]
    proposals :=
      [proposal 1 10 2 3 7 [10], proposal 2 10 1 3 7 [10]]
    exactlyOneChildrenOrProposals := true }

theorem one_leaf_lexical_tie_selects_alpha :
    arbitrate oneLeafLexicalTie = .ok
      { selected := [oneLeafLexicalTie.proposals[1]]
        totalCost := 3
        totalUtility := 7
        nodeUsage := [(10, 3)] } := by
  unfold oneLeafLexicalTie
  compute_arbiter

/-- Clojure case (c1): equal ties in distinct leaves. Local pruning and global
lexical ordering both retain `left-a` and `right-a`. -/
def differentLeavesLexicalTie : HierarchyInput :=
  { nodes := [node 10 10, ⟨good 20, good 5, some 1⟩, ⟨good 30, good 5, some 1⟩]
    proposals :=
      [proposal 1 20 2 2 5 [20, 10], proposal 2 20 1 2 5 [20, 10],
       proposal 3 30 3 2 5 [30, 10], proposal 4 30 4 2 5 [30, 10]]
    exactlyOneChildrenOrProposals := true }

theorem different_leaves_lexical_tie :
    arbitrate differentLeavesLexicalTie = .ok
      { selected := [differentLeavesLexicalTie.proposals[1],
          differentLeavesLexicalTie.proposals[2]]
        totalCost := 4
        totalUtility := 10
        nodeUsage := [(10, 4), (20, 2), (30, 2)] } := by
  unfold differentLeavesLexicalTie
  compute_arbiter

/-- Clojure case (c2) and item 4: numeric ids 10 and 9 are ordered by their
external `pr-str` ranks, so `:a10` (rank 1) precedes `:a9` (rank 2), and
likewise `:b10` (rank 3) precedes `:b9` (rank 4). -/
def keywordStringOrderAcrossLeaves : HierarchyInput :=
  { nodes := [node 10 2, ⟨good 20, good 1, some 1⟩, ⟨good 30, good 1, some 1⟩]
    proposals :=
      [proposal 10 20 1 1 1 [20, 10], proposal 9 20 2 1 1 [20, 10],
       proposal 109 30 4 1 1 [30, 10], proposal 110 30 3 1 1 [30, 10]]
    exactlyOneChildrenOrProposals := true }

theorem keyword_pr_str_order_beats_numeric_order :
    arbitrate keywordStringOrderAcrossLeaves = .ok
      { selected := [keywordStringOrderAcrossLeaves.proposals[0],
          keywordStringOrderAcrossLeaves.proposals[3]]
        totalCost := 2
        totalUtility := 2
        nodeUsage := [(10, 2), (20, 1), (30, 1)] } := by
  unfold keywordStringOrderAcrossLeaves
  compute_arbiter

/-- Clojure case (d): a three-level hierarchy in which the middle `team`
budget 7 forces `b-small` beside `a`; the outside proposal also fits root. -/
def middleBudgetBinds : HierarchyInput :=
  { nodes := [node 10 20, node 20 7, ⟨good 30, good 6, some 1⟩,
      ⟨good 40, good 6, some 1⟩, ⟨good 50, good 5, some 1⟩]
    proposals :=
      [proposal 1 30 1 5 8 [30, 20, 10], proposal 2 40 2 4 7 [40, 20, 10],
       proposal 3 40 3 2 4 [40, 20, 10], proposal 4 50 4 3 5 [50, 10]]
    exactlyOneChildrenOrProposals := true }

theorem three_level_middle_budget_binds :
    arbitrate middleBudgetBinds = .ok
      { selected := [middleBudgetBinds.proposals[0], middleBudgetBinds.proposals[2],
          middleBudgetBinds.proposals[3]]
        totalCost := 10
        totalUtility := 17
        nodeUsage := [(10, 10), (20, 7), (30, 5), (40, 2), (50, 3)] } := by
  unfold middleBudgetBinds
  compute_arbiter

/-- Clojure case (e): the limited leaf takes one proposal while the
unrestricted leaf takes both positive proposals. -/
def mixedSelectionLimits : HierarchyInput :=
  { nodes := [node 10 20, ⟨good 20, good 10, some 1⟩, node 30 10]
    proposals :=
      [proposal 1 20 1 2 5 [20, 10], proposal 2 20 2 2 4 [20, 10],
       proposal 3 30 3 2 3 [30, 10], proposal 4 30 4 3 4 [30, 10]]
    exactlyOneChildrenOrProposals := true }

theorem unrestricted_leaf_takes_two :
    arbitrate mixedSelectionLimits = .ok
      { selected := [mixedSelectionLimits.proposals[0], mixedSelectionLimits.proposals[2],
          mixedSelectionLimits.proposals[3]]
        totalCost := 7
        totalUtility := 12
        nodeUsage := [(10, 7), (20, 2), (30, 5)] } := by
  unfold mixedSelectionLimits
  compute_arbiter

end DarkTower.WarMachine.EngineeringBudgetArbiter
