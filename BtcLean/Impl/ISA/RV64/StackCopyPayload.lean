import BtcLean.Impl.ISA.RV64.StackCopyMove

/-!
  # Copying the allocated payload under the RV64 library contract

  The newly allocated element and payload are distinct. Initializing
  the element cannot modify the source or the memmove jump slot.
  The copy executes either inline or through the resolved stub.

  Checked claims:
  * After the second operator new, both paths reach offset 196.
  * The new payload contains the original bytes.
  * The source and all other live bytes outside the element survive.
-/

namespace BtcLean.Impl.ISA.RV64.StackCopy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word Keeps)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {fn bias sp guard fresh buf ptr : Word} {n : Nat}
  {t : State} {m : Memory} {r regs : Nat → Word}

/-- The constructor must have a resolved stub and a copy contract
when at least two bytes need moving. The jump slot avoids the header. -/
def Import (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn fresh : Word) (n : Nat) (m : Memory) : Prop :=
  1 < n → Memmove.Resolved p bias fn m ∧ Memmove.Runtime p live fn response ∧
    DisjointRead fresh 24 (bias + coreRV64MemmoveSlot) 8

/-- From the second allocation return, the linked constructor prepares
its element and copies the exact range through the checked branch. -/
theorem copyPayload
    (mapped : Text.Mapped (bias + coreRV64StackCopyBase) coreRV64StackCopy m)
    (read : Span p.readable buf n) (write : Span p.writable ptr n)
    (src : Span live buf n) (free : Span (fun a => ¬live a) ptr n)
    (apart : DisjointRead ptr n buf n)
    (source : Span p.readable (r 12) 24) (va : (r 12).toNat % 8 = 0)
    (space : Span p.writable fresh 24) (fa : fresh.toNat % 8 = 0)
    (input : readLE m (r 12 + 8) 8 = buf + word n)
    (start : readLE m (r 12) 8 = buf) (pos : 0 < n) (bound : n ≤ 520)
    (held : Acquired sp guard fresh n r regs) (addr : regs 10 = ptr)
    (ex : TextAccess p (bias + coreRV64StackCopyBase) coreRV64StackCopy.size)
    (aligned : sp.toNat % 16 = 0) (lib : Import p live response bias fn fresh n m) :
    ∃ u, ViaCopy p live response (bias + coreRV64StackCopyBase) fn sp buf ptr n
        ⟨bias + coreRV64StackCopyBase + 152, regs, m⟩ u ∧
      Copied live (bias + coreRV64StackCopyBase) sp guard fresh buf ptr n r m u := by
  obtain ⟨s, path, site⟩ := copyData mapped read write apart source va space fa
    input start pos bound held addr ex
  refine transfer path site ex.1 aligned pos bound read src write free ?_
  intro many
  obtain ⟨⟨image, exec, slot, value, bit⟩, runtime, gap⟩ := lib many
  refine ⟨⟨path.mapped image exec.2, exec, slot, ?_, bit⟩, runtime⟩
  have branch := site.2
  rw [ite_eq_right (by omega)] at branch
  rw [branch.2.2.2.2.2, prepared_frame _ _ _ _ _ _ gap, value]

/-- The copied bytes are the pre-constructor input bytes when the
source is separate from the 24-byte element under construction. -/
theorem Copied.bytes {base : Word} (h : Copied live base sp guard fresh buf ptr n r m t)
    (gap : DisjointRead fresh 24 buf n)
    (i : Nat) (hi : i < n) : t.mem (ptr + word i) = m (buf + word i) :=
  (h.2.2.2 i hi).trans ((prepared_frame m fresh ptr n).byte gap hi)

/-- A live read outside the new element is unchanged by the stores
and either form of byte copy. -/
theorem Copied.read {base a : Word} {k : Nat} (h : Copied live base sp guard fresh buf ptr n r m t)
    (span : Span live a k) (gap : DisjointRead fresh 24 a k) :
    readLE t.mem a k = readLE m a k :=
  (h.2.2.1.read span).trans (prepared_frame m fresh ptr n a k gap)

end BtcLean.Impl.ISA.RV64.StackCopy
