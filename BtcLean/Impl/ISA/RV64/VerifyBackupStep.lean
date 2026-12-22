import BtcLean.Impl.ISA.RV64.VerifyBackupRequest

/-!
  # One RV64 stack backup iteration

  The verifier clears the header before asking the allocator for
  the element buffer. It then copies exactly one element using the
  linked one-byte path or the resolved memmove stub.

  Checked claims:
  * A legal nonempty input item reaches the next cursor test.
  * The result holds the original bytes, including on the bulk path.
  * Only this slot and its own buffer may change.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp allocate)
open VerifySequencePool (permissions respond)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open Verify

variable {r : Nat → Word} {m heap : Memory} {s t : State}
  {slot src buf a : Word} {xs : List UInt8} {n : Nat}

/-- Each slot needs one checked allocation and a transfer whose path
depends on the exact byte count. -/
def ViaBackupItem (slot buf : Word) (n : Nat) (s t : State) : Prop :=
  ∃ u, ViaBackupNew (coreRV64VerifyScriptBase + 772) (word n) (buffer slot) s u ∧
    ViaElement permissions backupReply coreRV64VerifyScriptBase 0x5300 sp buf (buffer slot) n u t

/-- The verifier advances the two cursors, retains the original
arguments and publishes the new vector without changing other items. -/
def StoredItem (r : Nat → Word) (slot src : Word) (xs : List UInt8) (s t : State) : Prop :=
  t.pc = (if s.regs 27 = src + 24 then coreRV64VerifyScriptBase + 956
    else coreRV64VerifyScriptBase + 834) ∧
  Live r sp 0x6028 t.regs ∧ t.regs 18 = s.regs 18 ∧ t.regs 26 = s.regs 26 ∧
  t.regs 27 = s.regs 27 ∧ t.regs 21 = slot + 24 ∧ t.regs 22 = src + 24 ∧
  Output.Holds t.mem slot (buffer slot) (buffer slot + word xs.length) xs ∧
  ∀ a k, DisjointRead slot 24 a k → DisjointRead (buffer slot) xs.length a k →
    readLE t.mem a k = readLE s.mem a k

/-- The checked allocation and transfer copy a single stack item
through its cursor test. A one-byte item never needs memmove. -/
theorem backupStep (code : BackupCode s.mem)
    (pc : s.pc = coreRV64VerifyScriptBase + 834) (live : Live r sp 0x6028 s.regs)
    (dst : BackupSlot slot) (atSlot : s.regs 21 = slot) (atSrc : s.regs 22 = src)
    (item : BackupItem s.mem src buf xs) :
    ∃ t, ViaBackupItem slot buf xs.length s t ∧ StoredItem r slot src xs s t := by
  obtain ⟨u, alloc, back, kept, ptr, len, same, clear⟩ :=
    backupRequest code pc live (atSlot.symm ▸ dst) (atSrc.symm ▸ item)
  rw [atSlot] at alloc ptr clear
  have slotEq := (same 21 (by decide)).trans atSlot
  have srcEq := (same 22 (by decide)).trans atSrc
  obtain ⟨header, _⟩ := dst.before item.bound item.header
  obtain ⟨payload, apart⟩ := dst.before item.bound item.bytes
  have source := item.after clear header payload
  have image := clear.mapped dst.safe.1 code.text
  have jump : Memmove.Resolved permissions 0 0x5300 u.mem := by
    obtain ⟨stub, exec, read, jump, even⟩ := code.library
    refine ⟨clear.mapped ?_ stub, exec, read, (clear _ _ dst.safe.2).trans jump, even⟩
    exact (dst.before item.bound (by decide +kernel)).1
  have top : sp.toNat % 16 = 0 := by decide
  obtain ⟨t, transfer, result⟩ := copyElement (bias := 0) (fn := 0x5300)
    (response := backupReply) (buf := buf) back image code.ex
    (by rw [slotEq]; exact dst.safe.1) (by rw [srcEq]; exact item.read)
    (by rw [srcEq]; exact item.align) (by rw [slotEq]; exact dst.write.1)
    (by rw [slotEq]; exact dst.write.2) item.input (by rw [ptr]; exact (dst.space item.bound).2.1)
    (by rw [ptr]; exact apart) (by rw [slotEq, srcEq]; exact header)
    (by rw [ptr, slotEq]; exact dst.apart item.bound)
    kept len top item.pos item.bound (by rw [srcEq]; exact source.holds.1.1)
    (by rw [srcEq]; exact source.holds.1.2.1)
    (fun _ => ⟨jump, moves _, by rw [slotEq]; exact dst.safe.2⟩)
  have holds := result.holds (xs := xs) (by rw [slotEq]; exact payload)
    (by rw [slotEq, ptr]; exact (dst.apart item.bound).flip) source.holds.2
  have effect : ∀ a k, DisjointRead slot 24 a k → DisjointRead (buffer slot) xs.length a k →
      readLE t.mem a k = readLE s.mem a k := by
    intro a k head data
    exact (result.read (by rw [slotEq]; exact head) (by rw [ptr]; exact data)).trans
      (clear _ _ head)
  obtain ⟨next, regs, witness, stack, limit, dest, cursor, _⟩ := result
  rw [ptr] at transfer
  rw [ptr, slotEq] at holds
  rw [same 27 (by decide), srcEq] at next
  rw [slotEq] at dest
  rw [srcEq] at cursor
  exact ⟨t, ⟨u, alloc, transfer⟩, next, regs, witness.trans (same 18 (by decide)),
    stack.trans (same 26 (by decide)), limit.trans (same 27 (by decide)), dest,
    cursor, holds, effect⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
