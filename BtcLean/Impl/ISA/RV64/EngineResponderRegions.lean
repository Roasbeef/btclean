import BtcLean.Impl.ISA.RV64.EngineResponder

/-!
  # Allocation and stack regions for the RV64 entry witness

  Live caller data exclude both the nested frames below NewEngine
  and the allocation windows. The heap grows by one reserved window
  per typed response. The region used for code is never writable.

  Checked claims:
  * Every constructor allocation fits in a fresh aligned window.
  * The pure responder satisfies Objects and StackAllocations.
  * The returned engine and pair lie outside all parser frames.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 16384

/-- Code lies in the linked text region. The stack and the seven heap
windows have write access. The fixture data and images are readable. -/
def permissions : Permissions where
  executable x := 0x10000 ≤ x.toNat ∧ x.toNat < 0x400000
  readable x := x.toNat < 0x4070000
  writable x := (0x7000 ≤ x.toNat ∧ x.toNat < 0x9000) ∨
    (0x4000000 ≤ x.toNat ∧ x.toNat < 0x4070000)
  protectedCode := by intro x text write; omega

/-- The caller protects its frame and static data during allocation.
The nested parser and opcode frames are below the protected region. -/
def live (x : Word) : Prop :=
  x.toNat < 0x4000000 ∧ (x.toNat < 0x7000 ∨ old.toNat ≤ x.toNat)

variable {a b : Word} {n k : Nat} {keep : Word → Prop}

/-- Numeric bounds imply all bytes have the required permission. -/
theorem interval (fits : a.toNat + n ≤ 2 ^ 64)
    (allow : ∀ x : Word, a.toNat ≤ x.toNat → x.toNat < a.toNat + n → keep x) :
    Span keep a n := by
  refine ⟨fits, ?_⟩
  intro i hi
  apply allow
  all_goals
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
    omega

/-- Nonoverlapping numeric intervals give disjoint machine reads. -/
theorem separate (left : a.toNat + n ≤ 2 ^ 64) (right : b.toNat + k ≤ 2 ^ 64)
    (apart : a.toNat + n ≤ b.toNat ∨ b.toNat + k ≤ a.toNat) :
    DisjointRead a n b k := by
  intro i hi
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b.toNat + i < 2 ^ 64)]
  omega

/-- All seven reserved addresses are separated by 64 KiB. -/
theorem address {i : Nat} (hi : i ≤ 6) :
    (window i).toNat = 0x4000000 + 0x10000 * i := by
  rw [window, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- All protected bytes lie below the next available allocation. -/
def Before (keep : Word → Prop) (i : Nat) : Prop :=
  ∀ x, keep x → x.toNat < (window i).toNat

/-- The initial live set misses all seven windows. -/
theorem initial : Before live 0 := fun _ h => h.1

/-- Adding an object within a window preserves the next free bound. -/
theorem Before.add {i : Nat} (h : Before keep i) (hi : i < 6) (fit : n ≤ 0x10000) :
    Before (withObject keep (window i) n) (i + 1) := by
  intro x hx
  rw [address (by omega)]
  rcases hx with prior | ⟨j, hj, rfl⟩
  · have seen := h x prior
    rw [address (by omega)] at seen
    omega
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, address (by omega)]
    exact lt_of_le_of_lt (Nat.mod_le _ _) (by have := Nat.mod_le j (2 ^ 64); omega)

/-- Each successive window is nonnil, aligned and accessible outside
the prior live objects and the constructor frame. -/
theorem Before.allocate {i : Nat} (h : Before keep i) (hi : i ≤ 6) (fit : n ≤ 0x10000) :
    Allocated permissions keep old (window i) n := by
  have start := address hi
  have lower : old.toNat + 296 ≤ (window i).toNat := by
    change 0x7f38 + 296 ≤ (window i).toNat
    omega
  have endOk : (window i).toNat + n ≤ 2 ^ 64 := by omega
  refine ⟨⟨?_, interval endOk ?_, interval endOk ?_⟩, interval endOk ?_, ?_,
    separate endOk (by decide) (.inr lower)⟩
  · intro zero
    rw [zero] at start
    change 0 = 0x4000000 + 0x10000 * i at start
    omega
  · intro x lo up
    change x.toNat < 0x4070000
    omega
  · intro x lo _ alive
    exact Nat.not_lt_of_le lo (h x alive)
  · intro x lo up
    right
    omega
  · rw [start]
    omega

variable {r : Nat → Word} {m : Memory}

/-- For every constructor start, both newobject requests receive
disjoint allocations with the required live bytes preserved. -/
theorem objects : Objects permissions live respond old r m := by
  constructor
  · intro s _ call
    exact ⟨_, engineReply call, resumes _ _ _, initial.allocate (by decide) (by decide)⟩
  · intro vm t via s _ call
    rw [enginePtr via]
    exact ⟨_, pairReply call, resumes _ _ _,
      (initial.add (by decide) (by decide)).allocate (by decide) (by decide)⟩

/-- Once the two objects have been allocated, both stack requests
receive fresh, nonoverlapping storage with the required capacities. -/
theorem stackAllocations : StackAllocations permissions live respond old r m := by
  intro vm pair u path
  obtain ⟨rfl, rfl⟩ := pairPtrs path
  have room : Before (roots live (window 0) (window 1)) 2 :=
    (initial.add (by decide) (by decide)).add (by decide) (by decide)
  constructor
  · intro s _ call
    exact ⟨_, mainReply call, resumes _ _ _, room.allocate (by decide) (by decide)⟩
  · intro main v via s _ call
    rw [mainPtr via]
    exact ⟨_, altReply call, resumes _ _ _,
      (room.add (by decide) (by decide)).allocate (by decide) (by decide)⟩

/-- Every allocation window is outside the parser, constructor and
nested link spill for reads within its capacity. -/
theorem clear {i : Nat} (hi : i ≤ 6) (fit : n ≤ 0x10000) : Clear old (window i) n := by
  have start := address hi
  have lo : 0x9000 ≤ (window i).toNat := by omega
  have top : (window i).toNat + n ≤ 2 ^ 64 := by omega
  refine ⟨separate (by decide) top (.inl ?_), separate (by decide) top (.inl ?_),
    separate (by decide) top (.inl ?_)⟩
  all_goals exact le_trans (by decide) lo

/-- The constructor's two actual newobject results both satisfy the
separation conditions needed for nested parsing. -/
theorem apart : ∀ vm pair t, ViaPair permissions live respond old vm pair r m t →
    Clear old vm 440 ∧ Clear old pair 48 := by
  intro vm pair t h
  obtain ⟨rfl, rfl⟩ := pairPtrs h
  exact ⟨clear (by decide) (by decide), clear (by decide) (by decide)⟩

end BtcLean.Impl.ISA.RV64.EngineWitness
