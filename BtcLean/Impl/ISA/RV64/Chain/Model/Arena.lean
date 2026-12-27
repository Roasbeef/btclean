import BtcLean.Impl.ISA.RV64.Chain.Go.Program
import BtcLean.Impl.ISA.RV64.WideBlock
import BtcLean.Impl.ISA.Symbolic.Spares

/-!
  # A simple Go program that meets the assumptions about the runtime

  The proofs about btcd assume contracts for the runtime and for libraries.
  Contracts that contradict each other would make these proofs empty. This
  directory builds one program that meets all contracts.

  The heap of this program is a row of words. One word outside the row counts
  the words in use, and no word is ever freed. The buffer of the write barrier
  never counts as in use. Each function of the library is a Lean function from
  states to states.

  Checked claims:
  * `leads_serve` and `leads_served`: a call of the library leads to every property
    of the state that its function returns.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

/-- The address of the word that counts the heap words in use. -/
abbrev counter : Word := 0x10000000#64

/-- The buffer of the write barrier. -/
abbrev buffer : Word := 0x10000040#64

/-- The number of heap words in use. The heap has 2 ^ 24 words. -/
def used (m : Memory) : Nat := min 0x1000000 (readLE m counter 8).toNat

/-- The code and the constants of the binary lie below the writable memory. The
inputs lie in writable memory, because an object can have fields that the program
writes next to its inputs. -/
def access : Permissions where
  executable x := x.toNat < 0xa00000
  readable _ := True
  writable x := 0x0f001000 ≤ x.toNat
  protectedCode _ low high := by omega

/-- The heap starts at `0x10000100` and ends at `0x18000100`. Everything counts
as in use except for its free words and the buffer of the write barrier. -/
def heap : GoHeap where
  records := Hits (counter, 8)
  live m x := (x.toNat < 0x10000100 + 8 * used m ∨ 0x18000100 ≤ x.toNat) ∧ ¬Hits (buffer, 64) x
  room m := 8 * (0x1000000 - used m)
  charge n := 8 * ((n + 7) / 8)
  floor := 0x20000000
  self m x h := by
    have h : (x - counter).toNat < 8 := h
    constructor
    · left
      bv_omega
    · intro other
      have other : (x - buffer).toNat < 64 := other
      bv_omega
  nil m := by
    constructor
    · left
      simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat]
      omega
    · unfold Hits
      decide
  view m out same := by
    have eq : used out = used m := by
      unfold used
      rw [read_agree same]
    simp only [eq, and_self]

/-- The program whose library function at each address is given by `serve`. -/
def program (serve : Word → State → State) : Program where
  p := access
  lib := ⟨fun s => Frozen access s.mem (serve s.pc s).mem, fun s t => t = serve s.pc s⟩
  heap := heap
  thread := 0x0f000000#64
  top := 0x30000000
  deep := 0x1000
  fee := 0x10000
  tidy _ := True
  tidy_view _ _ _ h := h
  keep _ _ ready reply := reply ▸ ready
  top_le := by decide
  stack x floor _ := ⟨trivial, by
    change 0x20000000 ≤ x.toNat at floor
    change 0x0f001000 ≤ x.toNat
    omega⟩
  records_off x mine := by
    have mine : (x - counter).toNat < 8 := mine
    change x.toNat < 0x20000000 ∨ _
    left
    bv_omega

variable {serve : Word → State → State} {f : State → State} {post : State → Prop}
  {pc : Word} {r : Nat → Word} {m : Memory}

/-- A call leads to the state that the library gives for its arguments. -/
theorem leads_served {t : State} (at_ : serve pc ⟨pc, r, m⟩ = t) (frozen : Frozen access m t.mem)
    (out : post t) : Leads (program serve).p (program serve).lib ⟨pc, r, m⟩ post := by
  subst at_
  exact .call frozen ⟨_, rfl⟩ fun t eq => .done (eq ▸ out)

/-- A call leads to the state that the function returns. -/
theorem leads_serve (at_ : serve pc = f) (frozen : Frozen access m (f ⟨pc, r, m⟩).mem)
    (out : post (f ⟨pc, r, m⟩)) :
    Leads (program serve).p (program serve).lib ⟨pc, r, m⟩ post :=
  leads_served (congrFun at_ _) frozen out

end BtcLean.Impl.ISA.RV64.Chain.Model
