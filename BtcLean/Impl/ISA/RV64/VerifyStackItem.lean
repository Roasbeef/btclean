import BtcLean.Impl.ISA.RV64.VerifyStackPool
import BtcLean.Impl.ISA.RV64.VerifyBackupItem
import BtcLean.Impl.ISA.RV64.VerifyCopyNullElement

/-!
  # Copying one item of any stack in the RV64 verifier

  The linked loop copies one vector per iteration. An empty item needs no
  allocation. Any other item needs one allocation and one transfer. The
  index of the item selects its storage in the saved region.

  Checked claims:
  * Each iteration stores the item at its index and advances both cursors.
  * It changes nothing outside the header and payload of that index.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp allocate)
open VerifySequencePool (permissions respond)
open Flagged (backup BackupCode BackupItem)
open Verify

set_option maxRecDepth 65536

variable {r : Nat → Word} {m heap : Memory} {s t : State} {src buf : Word} {i n : Nat}
  {xs : List UInt8}

/-- The address of a saved payload. An empty vector has a null pointer. -/
def place (i : Nat) (xs : List UInt8) : Word := if xs = [] then 0 else area i

/-- One readable item of the original stack, which may be empty. -/
def SourceItem (m : Memory) (src buf : Word) (xs : List UInt8) : Prop :=
  if xs = [] then buf = 0 ∧ Span permissions.readable src 24 ∧ src.toNat % 8 = 0 ∧
    src.toNat + 24 ≤ backup.toNat ∧ Output.Header m src 0 0 0
  else BackupItem m src buf xs

/-- The path of one iteration. Only a nonempty item calls the allocator,
and only an item with at least two bytes calls memmove. -/
def ViaItem (i : Nat) (buf : Word) (xs : List UInt8) (s t : State) : Prop :=
  if xs = [] then CheckedTrace permissions s t
  else ∃ u, Eval.Numeric.ViaNew permissions (fun _ => True) stackReply coreRV64OperatorNewBase
      (coreRV64VerifyScriptBase + 772) sp (word xs.length) (area i) s u ∧
    ViaElement permissions stackReply coreRV64VerifyScriptBase 0x5300 sp buf (area i)
      xs.length u t

/-- After an iteration the item is stored and the loop either continues
with the next index or leaves for the installation block. -/
structure Stored (r : Nat → Word) (i : Nat) (src : Word) (xs : List UInt8) (s t : State) :
    Prop where
  /-- The end cursor decides between the loop head and its exit. -/
  pc : t.pc = if s.regs 27 = src + 24 then coreRV64VerifyScriptBase + 956
    else coreRV64VerifyScriptBase + 834
  /-- The verifier's own registers are live. -/
  live : Live r sp 0x6028 t.regs
  /-- The witness, the main stack and the end cursor are unchanged. -/
  same : t.regs 18 = s.regs 18 ∧ t.regs 26 = s.regs 26 ∧ t.regs 27 = s.regs 27
  /-- Both cursors advance by one header. -/
  next : t.regs 21 = cell (i + 1) ∧ t.regs 22 = src + 24
  /-- The saved vector holds the item with exact capacity. -/
  holds : Output.Holds t.mem (cell i) (place i xs) (place i xs + word xs.length) xs
  /-- Only this item's storage changes. -/
  frame : ∀ a k, DisjointRead (cell i) 24 a k → DisjointRead (area i) xs.length a k →
    readLE t.mem a k = readLE s.mem a k

/-- A write to the saved region leaves each source item intact. -/
theorem SourceItem.stored (item : SourceItem m src buf xs)
    (change : Framed m heap backup regionSize) : SourceItem heap src buf xs := by
  unfold SourceItem at item ⊢
  split at item <;> rename_i test
  · rw [ite_eq_left test]
    obtain ⟨null, read, align, early, head⟩ := item
    exact ⟨null, read, align, early, head.after fun j hj => change _ _
      ((EngineWitness.separate (by decide) read.1 (.inr early)).field j 8 hj)⟩
  rw [ite_eq_right test]
  exact item.after change (EngineWitness.separate (by decide) item.read.1 (.inr item.header))
    (EngineWitness.separate (by decide) item.input.1 (.inr item.bytes))

/-- Writes to the saved region preserve the images that the loop needs. -/
theorem code_stored (code : BackupCode m) (change : Framed m heap backup regionSize) :
    BackupCode heap := by
  apply code.after change
  intro b k _ hi
  exact EngineWitness.separate (by decide) (hi.trans (by decide)) (.inr (hi.trans (by decide)))

/-- One iteration of the linked loop copies the item at the current index. -/
theorem copyItem (code : BackupCode s.mem) (pc : s.pc = coreRV64VerifyScriptBase + 834)
    (live : Live r sp 0x6028 s.regs) (legal : i < 1000) (dst : s.regs 21 = cell i)
    (source : s.regs 22 = src) (item : SourceItem s.mem src buf xs) :
    ∃ t, ViaItem i buf xs s t ∧ Stored r i src xs s t := by
  have write := cellWrite legal
  have text : DisjointRead (cell i) 24 coreRV64VerifyScriptBase verdictCode.size :=
    (cellBefore (n := 0) legal (by decide) (by decide +kernel)).1
  obtain ⟨site, rs, heap⟩ := s
  dsimp only at code pc live dst source item
  subst pc
  unfold SourceItem at item
  split at item
  · rename_i empty
    subst empty
    obtain ⟨_, read, align, early, head⟩ := item
    obtain ⟨t, path, next, held, w, st, stop, c, d, copied, effect⟩ :=
      copyNullElement code.text (dst.symm ▸ text) (source.symm ▸ read) (source.symm ▸ align)
        (dst.symm ▸ write.1) (dst.symm ▸ write.2) live
        (by rw [dst, source]; exact (cellBefore (n := 0) legal (by decide) early).1)
        (by rw [source]; exact head.1) (by rw [source]; exact head.2.1) code.ex
    rw [dst] at c copied effect
    rw [source] at next d
    refine ⟨t, by rw [ViaItem, ite_eq_left rfl]; exact path, ⟨next, held, ⟨w, st, stop⟩,
      ⟨c.trans (cell_succ i), d⟩, ?_, fun a k gap _ => effect a k gap⟩⟩
    rw [place, ite_eq_left rfl]
    exact ⟨copied, by simp⟩
  rename_i full
  have move : DisjointRead (cell i) 24 (0 + coreRV64MemmoveSlot) 8 :=
    (cellBefore (n := 0) legal (by decide) (by decide)).1
  obtain ⟨call, path, target, link, arg, held, len, keep, _, clear⟩ :=
    requestCopyPayload (buf := buf) (n := xs.length) code.text
      (dst.symm ▸ text) (source.symm ▸ item.read)
      (source.symm ▸ item.align) (dst.symm ▸ write.1) (dst.symm ▸ write.2) live item.pos
      item.bound (by rw [source]; exact item.holds.1.1)
      (by rw [source]; exact item.holds.1.2.1) code.ex
  rw [dst] at clear
  have atNew : call.pc = coreRV64OperatorNewBase := target
  have slot : call.regs 21 = cell i := (keep 21 (by decide)).trans dst
  have reply := payloadReply atNew held.1 link arg slot legal item.pos item.bound
  have abi := VerifyPairExample.allocated (fun _ => True) call (area i)
  let u := allocate call (area i)
  have alloc : Eval.Numeric.ViaNew permissions (fun _ => True) stackReply
      coreRV64OperatorNewBase (coreRV64VerifyScriptBase + 772) sp (word xs.length) (area i)
      ⟨coreRV64VerifyScriptBase + 834, rs, heap⟩ u :=
    ⟨call, u, path, atNew, atNew.symm ▸ path.mapped code.allocator code.entry.2,
      atNew.symm ▸ code.entry, held.1, link, arg, reply, abi, rfl, .refl⟩
  have same : ∀ j, j ∈ [18, 21, 22, 26, 27] → u.regs j = rs j := by
    intro j hj
    exact (abi.2.1 j (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
      omega)).trans (keep j hj)
  have back : u.pc = coreRV64VerifyScriptBase + 772 := link
  have ptr : u.regs 10 = area i := rfl
  have size : u.regs 25 = word xs.length := (abi.2.1 25 (by decide)).trans len
  have slotEq := (same 21 (by decide)).trans dst
  have srcEq := (same 22 (by decide)).trans source
  obtain ⟨header, _⟩ := cellBefore legal item.bound item.header
  obtain ⟨payload, apart⟩ := cellBefore legal item.bound item.bytes
  have kept := item.after clear header payload
  have image := clear.mapped text code.text
  have own := cellApart (k := 0) legal legal item.bound
  have jump : Memmove.Resolved permissions 0 0x5300 u.mem := by
    obtain ⟨stub, exec, read, jump, even⟩ := code.library
    exact ⟨clear.mapped (cellBefore (n := 0) legal (by decide) (by decide +kernel)).1 stub,
      exec, read, (clear _ _ move).trans jump, even⟩
  obtain ⟨t, transfer, result⟩ := copyElement (bias := 0) (fn := 0x5300)
    (response := stackReply) (buf := buf) (s := u) back image code.ex
    (by rw [slotEq]; exact text) (by rw [srcEq]; exact item.read)
    (by rw [srcEq]; exact item.align) (by rw [slotEq]; exact write.1)
    (by rw [slotEq]; exact write.2) item.input
    (by rw [ptr]; exact (areaSpace legal item.bound).2.1)
    (by rw [ptr]; exact apart) (by rw [slotEq, srcEq]; exact header)
    (by rw [ptr, slotEq]; exact own.1)
    (held.resumed abi) size (by decide) item.pos item.bound (by rw [srcEq]; exact kept.holds.1.1)
    (by rw [srcEq]; exact kept.holds.1.2.1)
    (fun _ => ⟨jump, moves _, by rw [slotEq]; exact move⟩)
  have holds := result.holds (xs := xs) (by rw [slotEq]; exact payload)
    (by rw [slotEq, ptr]; exact own.1.flip) kept.holds.2
  have effect : ∀ a k, DisjointRead (cell i) 24 a k → DisjointRead (area i) xs.length a k →
      readLE t.mem a k = readLE heap a k := by
    intro a k head data
    exact (result.read (by rw [slotEq]; exact head) (by rw [ptr]; exact data)).trans
      (clear _ _ head)
  obtain ⟨next, regs, witness, stack, limit, dest, cursor, _⟩ := result
  rw [ptr] at transfer
  rw [ptr, slotEq] at holds
  rw [same 27 (by decide), srcEq] at next
  rw [slotEq] at dest
  rw [srcEq] at cursor
  refine ⟨t, by rw [ViaItem, ite_eq_right full]; exact ⟨u, alloc, transfer⟩,
    ⟨next, regs, ⟨witness.trans (same 18 (by decide)), stack.trans (same 26 (by decide)),
      limit.trans (same 27 (by decide))⟩, ⟨dest.trans (cell_succ i), cursor⟩, ?_, effect⟩⟩
  rw [place, ite_eq_right full]
  exact holds

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup
