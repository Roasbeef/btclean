import BtcLean.Impl.ISA.RV64.GrowList
import BtcLean.Impl.ISA.RV64.ProgramScriptRun
import BtcLean.Impl.ISA.RV64.ScriptHashRedeemRun

/-!
  # The tools of verifyWitnessProgram for a key hash on RV64

  These are the linked code, the tables and the runtime calls that
  verifyWitnessProgram needs for a version-zero program of 20 bytes.

  Checked claims:
  * The tools stay valid while the inputs are unchanged, and more inputs do no
    harm.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record)

variable {p : Permissions} {lib : Library} {H : GoHeap} {I J : Word → Prop} {m heap : Memory}
  {e : Nat}

/-- Linked code stays linked. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Linked.move {t : Word × Array (BitVec 8)}
    (h : Linked p I m t) (sub : ∀ x, I x → J x) (same : ∀ x, I x → heap x = m x) :
    Linked p J heap t :=
  ⟨h.1, h.2.1.mono sub, fun i hi => (same _ (h.2.1.2 i hi)).trans (h.2.2 i hi)⟩

/-- The code and the runtime calls. -/
structure VerifyTools (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop)
    (m : Memory) (e : Nat) : Prop where
  /-- The function. -/
  code : Linked p I m (btcdRV64VerifyWitnessProgramBase, btcdRV64VerifyWitnessProgram)
  /-- payToPubKeyHashScript. -/
  pay : PayTools p lib H I m e
  /-- checkScriptParses. -/
  parser : Linked p I m (btcdRV64CheckScriptParsesBase, btcdRV64CheckScriptParses)
  /-- The Next method of the tokenizer. -/
  next : Linked p I m (btcdRV64NextBase, btcdRV64Next)
  /-- setStack. -/
  set : Linked p I m (btcdRV64SetStackBase, btcdRV64SetStack)
  /-- DropN. -/
  drop : Linked p I m (btcdRV64DropNBase, btcdRV64DropN)
  /-- nipN. -/
  nip : Linked p I m (btcdRV64NipNBase, btcdRV64NipN)
  /-- getStack. -/
  get : Linked p I m (btcdRV64GetStackBase, btcdRV64GetStack)
  /-- The jump to makeslice. -/
  makeJump : Linked p I m (btcdRV64MakeSliceTrampolineBase, btcdRV64MakeSliceTrampoline)
  /-- makeslice. -/
  make : Linked p I m (btcdRV64MakeSliceBase, btcdRV64MakeSlice)
  /-- The descriptor of the slice of bytes. -/
  desc : Span p.readable btcdRV64ByteSliceTypeBase btcdRV64ByteSliceType.size ∧
    Span I btcdRV64ByteSliceTypeBase btcdRV64ByteSliceType.size ∧
    Mapped btcdRV64ByteSliceTypeBase btcdRV64ByteSliceType m
  /-- The write barrier is off. -/
  barrier : Span I btcdRV64Barrier 4 ∧ DataAccess p.readable btcdRV64Barrier 4 ∧
    readLE m btcdRV64Barrier 4 = 0
  /-- The opcode tables, with an empty script. -/
  tables : ScriptHash.Tables p I 0 [] m
  /-- Each opcode record can be read. -/
  records : DataAccess p.readable btcdRV64Slot 8 ∧ DataAccess p.readable btcdRV64OpcodesBase 1 ∧
    ∀ op, DataAccess p.readable (record btcdRV64OpcodesBase op + 24) 8
  /-- The contract of growslice for the script list. -/
  grows : GrowsList p lib H
  /-- The contract of makeslice for the stack headers. -/
  makes : MakesTables p lib H

/-- A constant stays in place. -/
private theorem carried {t : Word × Array (BitVec 8)} (h : Constant p I m t)
    (sub : ∀ x, I x → J x) (same : ∀ x, I x → heap x = m x) : Constant p J heap t :=
  ⟨h.1, h.2.1.mono sub, fun i hi => (same _ (h.2.1.2 i hi)).trans (h.2.2 i hi)⟩

/-- The tools of payToPubKeyHashScript stay valid. -/
theorem PayTools.carry (h : PayTools p lib H I m e) (sub : ∀ x, I x → J x)
    (same : ∀ x, I x → heap x = m x) : PayTools p lib H J heap e where
  code := h.code.move sub same
  objectJump := h.objectJump.move sub same
  object := h.object.move sub same
  growJump := h.growJump.move sub same
  grow := h.grow.move sub same
  moveJump := h.moveJump.move sub same
  move := h.move.move sub same
  bufferJump := h.bufferJump.move sub same
  buffer := h.buffer.move sub same
  copyJump := h.copyJump.move sub same
  copy := h.copy.move sub same
  header := carried h.header sub same
  byte := carried h.byte sub same
  makes := h.makes
  grows := h.grows
  moves := h.moves
  buffers := h.buffers
  copies := h.copies

/-- The tables serve every readable script. -/
theorem VerifyTools.lookup (h : VerifyTools p lib H I m e) {data : Word} {bytes : List UInt8}
    (read : Span p.readable data bytes.length) : ScriptHash.Tables p I data bytes m :=
  { h.tables with
    lookup := fun _ _ => ⟨h.records.1, h.records.2.1, read, h.records.2.2 _⟩ }

/-- All tools stay valid. -/
theorem VerifyTools.carry (h : VerifyTools p lib H I m e) (sub : ∀ x, I x → J x)
    (same : ∀ x, I x → heap x = m x) : VerifyTools p lib H J heap e where
  code := h.code.move sub same
  pay := h.pay.carry sub same
  parser := h.parser.move sub same
  next := h.next.move sub same
  set := h.set.move sub same
  drop := h.drop.move sub same
  nip := h.nip.move sub same
  get := h.get.move sub same
  makeJump := h.makeJump.move sub same
  make := h.make.move sub same
  desc := ⟨h.desc.1, h.desc.2.1.mono sub,
    fun i hi => (same _ (h.desc.2.1.2 i hi)).trans (h.desc.2.2 i hi)⟩
  barrier := ⟨h.barrier.1.mono sub, h.barrier.2.1,
    (Taproot.read_kept same h.barrier.1).trans h.barrier.2.2⟩
  tables :=
    let t := h.tables.after same
    ⟨t.slot.mono sub, t.records.mono sub, t.hits.mono sub, t.live, t.lookup⟩
  records := h.records
  grows := h.grows
  makes := h.makes

end BtcLean.Impl.ISA.RV64.WitnessKeyHash
