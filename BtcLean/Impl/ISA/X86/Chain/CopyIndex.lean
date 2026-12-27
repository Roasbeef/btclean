import BtcLean.Impl.ISA.X86.Chain.CopyLoop
import BtcLean.Impl.ISA.X86.Chain.Objects

/-!
  # A byte loop that counts on x86-64

  The compiler puts the same small loop into the functions that copy the bytes of a script. A
  register counts the bytes, and two others hold the start of the source and of the copy.

  Checked claims:
  * `copied_byte`: the end of one round.
  * `leads_moveLoop`, `leads_indexLoop`: the loop copies the whole string.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain (BytesAt Spells)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {lib : Library} {fs src d head done pc : Word} {u v q : Nat → Word}
  {g : Flags} {data : List UInt8} {start heap out : Memory} {i j k n s t : Nat} {kept : List Nat}

/-- The registers of the loop before the byte `i`. The register `j` counts up to the value `n` of
the register `k`. The registers `s` and `t` have the start of the source and of the copy. -/
def Copying (j k s t : Nat) (kept : List Nat) (src d : Word) (n : Nat) (v : Nat → Word) (i : Nat)
    (u : Nat → Word) : Prop :=
  u j = BitVec.ofNat 64 i ∧ u k = BitVec.ofNat 64 n ∧ u s = src ∧ u t = d ∧ Forward u ∧
    Keeps kept u v

/-- The end of the round for the byte `i`. The loop starts at `head` and ends at `done`. -/
def CopiedByte (R : Nat → (Nat → Word) → Prop) (src d head done fs : Word) (n i : Nat)
    (heap : Memory) (t : State) : Prop :=
  t.pc = (if i + 1 = n then done else head) ∧ t.fsBase = fs ∧
    Changes [(d + BitVec.ofNat 64 i, 1)] heap t.mem ∧
    readLE t.mem (d + BitVec.ofNat 64 i) 1 = readLE heap (src + BitVec.ofNat 64 i) 1 ∧
    R (i + 1) t.regs

/-- The comparison of the counter with the number of bytes ends the round. -/
theorem copied_byte {R : Nat → (Nat → Word) → Prop} (lt : i < n) (small : n < 2 ^ 64)
    (at_ : pc = if BitVec.ofNat 64 n = BitVec.ofNat 64 i + 1#64 then done else head)
    (changes : Changes [(d + BitVec.ofNat 64 i, 1)] heap out)
    (same : readLE out (d + BitVec.ofNat 64 i) 1 = readLE heap (src + BitVec.ofNat 64 i) 1)
    (next : R (i + 1) q) :
    Leads p lib ⟨pc, q, g, out, fs⟩ (CopiedByte R src d head done fs n i heap) := by
  refine .done ⟨at_.trans ?_, rfl, changes, same, next⟩
  rw [show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) from (BitVec.ofNat_add ..).symm]
  by_cases last : i + 1 = n
  · rw [ite_eq_left last, ite_eq_left (by rw [last])]
  · rw [ite_eq_right last, ite_eq_right fun eq =>
      last ((ofNat_same small (by omega)).mp eq).symm]

/-- The whole loop, with a source that is apart from the copy. -/
theorem leads_moveLoop (some : 0 < data.length)
    (round : ∀ i u g heap, i < data.length → Frozen (user p) start heap →
      Shown (reads p) 1 (src + BitVec.ofNat 64 i, 1) →
      Owned (reads p) (writes p) 1 (d + BitVec.ofNat 64 i, 1) →
      Copying j k s t kept src d data.length v i u →
      Leads p lib ⟨head, u, g, heap, fs⟩
        (CopiedByte (Copying j k s t kept src d data.length v) src d head done fs data.length i
          heap))
    (source : Shown (reads p) 1 (src, data.length)) (same : Spells src data start)
    (gap : Apart (d, data.length) (src, data.length))
    (dst : Owned (reads p) (writes p) 1 (d, data.length)) (wrap : d.toNat + data.length < 2 ^ 64)
    (now : Copying j k s t kept src d data.length v 0 u) :
    Leads p lib ⟨head, u, g, start, fs⟩ (Reached done fs fun q out =>
      Changes [(d, data.length)] start out ∧ Spells d data out ∧
        Copying j k s t kept src d data.length v data.length q) :=
  leads_byteLoop some round source same gap dst wrap now

/-- The whole loop, with a source that no code can write. -/
theorem leads_indexLoop (some : 0 < data.length)
    (round : ∀ i u g heap, i < data.length → Frozen (user p) start heap →
      Shown (reads p) 1 (src + BitVec.ofNat 64 i, 1) →
      Owned (reads p) (writes p) 1 (d + BitVec.ofNat 64 i, 1) →
      Copying j k s t kept src d data.length v i u →
      Leads p lib ⟨head, u, g, heap, fs⟩
        (CopiedByte (Copying j k s t kept src d data.length v) src d head done fs data.length i
          heap))
    (source : BytesAt (user p) src data start)
    (dst : Owned (reads p) (writes p) 1 (d, data.length)) (wrap : d.toNat + data.length < 2 ^ 64)
    (now : Copying j k s t kept src d data.length v 0 u) :
    Leads p lib ⟨head, u, g, start, fs⟩ (Reached done fs fun q out =>
      Changes [(d, data.length)] start out ∧ Spells d data out ∧
        Copying j k s t kept src d data.length v data.length q) := by
  obtain ⟨shown, fixed⟩ := source.given.user
  exact leads_moveLoop some round shown source.same (apart_fixed fixed dst.write .refl .refl) dst
    wrap now

end BtcLean.Impl.ISA.X86.Chain
