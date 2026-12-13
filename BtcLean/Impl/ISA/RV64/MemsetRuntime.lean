import BtcLean.Impl.ISA.RV64.VerifyFrame
import BtcLean.Impl.ISA.RV64.Memset

/-!
  # A resolved libc memset in the RV64 verifier

  The imported function may clobber caller-saved registers and use
  the same reserved stack space as the interpreter. This contract
  covers only 32-byte zero fills at a resolved library entry. It
  imposes no postcondition on a Script result.

  Checked claims:
  * Each output byte is zero even if the library uses scratch space.
  * A read avoiding the output and the child frame retains its value.
  * A checked execution can be followed by an explicit external call.
-/

namespace BtcLean.Impl.ISA.RV64.Memset

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.Verify (child)

variable {p : Permissions} {fn : Word} {response : State → Option State}
  {s t u : State}

/-- The arguments and memory permissions needed by the resolved function.
The output and the reserved scratch stack are disjoint. -/
def Request (p : Permissions) (fn : Word) (s : State) : Prop :=
  s.pc = fn ∧ fn &&& ~~~1 = fn ∧ s.regs 1 &&& ~~~1 = s.regs 1 ∧
  s.regs 11 = 0 ∧ s.regs 12 = 32 ∧ (s.regs 2).toNat % 16 = 0 ∧
  Span p.writable (s.regs 10) 32 ∧
  Span p.readable (child (s.regs 2)) 1744 ∧ Span p.writable (child (s.regs 2)) 1744 ∧
  DisjointRead (child (s.regs 2)) 1744 (s.regs 10) 32

/-- Memset returns its original pointer, preserves the ABI registers,
writes the 32 bytes and may use its private stack. -/
def Filled (s t : State) : Prop :=
  t.pc = s.regs 1 ∧ t.regs 10 = s.regs 10 ∧
  (∀ j, j ∈ [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] →
    t.regs j = s.regs j) ∧
  Framed (storeLE 32 s.mem (s.regs 10) 0) t.mem (child (s.regs 2)) 1744

/-- A successful resolved runtime call implements the bounded fill
contract on all requests meeting its preconditions. -/
def Runtime (p : Permissions) (fn : Word) (response : State → Option State) : Prop :=
  ∀ s, Request p fn s → ∃ t, response s = some t ∧ Filled s t

/-- Every byte in the requested buffer was cleared. -/
theorem Filled.zero (req : Request p fn s) (done : Filled s t)
    (i : Nat) (hi : i < 32) : t.mem (s.regs 10 + BitVec.ofNat 64 i) = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, apart⟩ := req
  rw [done.2.2.2.byte apart hi]
  simp only [storeLE, BitVec.add_comm (s.regs 10), BitVec.add_sub_cancel]
  have small : (BitVec.ofNat 64 i).toNat < 32 := lt_of_le_of_lt (Nat.mod_le _ _) hi
  rw [ite_eq_left small]
  simp

/-- The fill preserves every read outside its destination and scratch frame. -/
theorem Filled.read (done : Filled s t) {a : Word} {n : Nat}
    (safe : DisjointRead (s.regs 10) 32 a n)
    (scratch : DisjointRead (child (s.regs 2)) 1744 a n) :
    readLE t.mem a n = readLE s.mem a n :=
  (done.2.2.2 _ _ scratch).trans (safe.read_store _ _)

/-- A checked path with exactly the listed external destinations in order.
Each segment up to a library call consists of actual machine steps. -/
def Via (p : Permissions) (fn : Word) (response : State → Option State) :
    List Word → State → State → Prop
  | [], s, u => CheckedTrace p s u
  | d :: ds, s, u => ∃ entry back,
      CheckedTrace p s entry ∧ Request p fn entry ∧ entry.regs 10 = d ∧
      response entry = some back ∧ Filled entry back ∧ Via p fn response ds back u

/-- Pure machine execution before the first library call preserves
the exact list of external writes. -/
theorem Via.prepend {ds : List Word} (path : CheckedTrace p s t)
    (tail : Via p fn response ds t u) : Via p fn response ds s u := by
  cases ds with
  | nil => exact path.trans tail
  | cons d ds =>
    obtain ⟨entry, back, run, rest⟩ := tail
    exact ⟨entry, back, path.trans run, rest⟩

/-- Library calls compose by concatenating their ordered destination lists. -/
theorem Via.append {ds es : List Word} (first : Via p fn response ds s t)
    (second : Via p fn response es t u) : Via p fn response (ds ++ es) s u := by
  induction ds generalizing s with
  | nil => exact Via.prepend first second
  | cons d ds ih =>
    obtain ⟨entry, back, path, req, arg, ret, done, rest⟩ := first
    exact ⟨entry, back, path, req, arg, ret, done, ih rest⟩

end BtcLean.Impl.ISA.RV64.Memset
