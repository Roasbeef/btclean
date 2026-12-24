import BtcLean.Impl.ISA.X86.VerifyItemFirstShift
import BtcLean.Impl.ISA.X86.VerifyUnlockSigMarker
import BtcLean.Impl.ISA.X86.VerifySavedPairFirstMarker

/-!
  # The first byte of the signature push in its real storage with optional payloads

  Either operand may be empty. An empty operand occupies its slot with
  a null pointer and owns no allocation.

  Checked claims:
  * The saved size and first byte agree with the independent push encoding.
  * Both vector payloads and the locking script remain readable.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

open Eval.Signature
open Eval.InlineInsert
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

variable {stub back done last after : State}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The original argument byte is outside all helper spills and both
stores install its value with a direct count of one. -/
theorem ItemSignatureInsert.installed
    (h : ItemSignatureInsert hash signature key array ptr address s t z)
    (ret : InsertReturn signature.length z out) :
    readLE out.mem (helperSP + 80 + 28) 4 = 1 ∧ out.mem (helperSP + 80) = z.mem (z.regs 2) := by
  obtain ⟨stub, _, _, st, _⟩ := ret.via
  have saved : readLE stub.mem (z.regs 2) 1 = readLE z.mem (z.regs 2) 1 := by
    apply AtShift.frame st
    rw [h.called.args.2.2, markerOffset]
    split_ifs <;> exact separate (by decide) (by decide) (by decide)
  rw [ret.mem, inserted, ← st.mem, placed, saved]
  constructor
  · rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide)),
      ← Next.readFour, Btcd.RiscV.readLE_store32]
    rfl
  simp [storeLE, word, Btcd.RiscV.readByte, BitVec.truncate]

/-- The one-byte direct object is the first byte of the exact push
header. The remaining header and the unchanged signature parse to
one token with no trailing bytes. -/
theorem ItemSignatureInsert.one
    (h : ItemSignatureInsert hash signature key array ptr address s t z)
    (ret : InsertReturn signature.length z out) (bound : signature.length ≤ 520) :
    Core.Storage out.mem (helperSP + 80) (helperSP + 80) 1 ∧
      ∃ op extra, Core.ScriptRange out.mem (helperSP + 80) (helperSP + 81) [op] ∧
        Spend.signatureHeader signature = op :: extra ∧
        Script.pushEncoding signature = op :: (extra ++ signature) ∧
        Script.Token.read op (extra ++ signature) = some (⟨op, signature⟩, []) := by
  obtain ⟨count, first⟩ := h.installed ret
  obtain ⟨op, extra, header, parse⟩ := Spend.signatureHeader_read bound
  have encode : Script.pushEncoding signature = op :: (extra ++ signature) := by
    rw [Spend.signaturePush bound, header, List.cons_append]
  have head := h.head
  rw [encode, List.head?_cons, Option.some.injEq] at head
  refine ⟨.inl ⟨count, by decide, rfl⟩, op, extra, ⟨rfl, by simp, ?_⟩, header, encode, parse⟩
  intro i hi
  have zero : i = 0 := by simp at hi; omega
  subst i
  rw [show word 0 = 0 from rfl, VectorFrame.addZero, first, head]
  rfl

/-- The 25-byte locking program is still stored in the preceding
inline object when the signature builder regains control. -/
theorem ItemSignatureInsert.locking
    (h : ItemSignatureInsert hash signature key array ptr address s t z)
    (ret : InsertReturn signature.length z out) (size : hash.length = 20) :
    Core.Storage out.mem (helperSP + 48) (helperSP + 48) 25 ∧
      Core.ScriptRange out.mem (helperSP + 48) (helperSP + 73)
        (Script.payToPubKeyHashScript hash) := by
  have start : Scan.Framed t.mem z.mem (builderSP - 8) 80 := by
    intro a n gap
    exact h.called.kept (gap.storeField 8 72 (by decide))
      (fun i hi => le_trans (by decide) (gap i hi))
  constructor
  · obtain ⟨stub, _, _, st, _⟩ := ret.via
    rw [ret.mem, inserted, ← st.mem]
    have first := h.start.code.after start (separate (by decide) (by decide) (by decide))
    have second := first.after (AtShift.frame st) (separate (by decide) (by decide) (by decide))
    exact second.after (placedFrame _ _) (separate (by decide) (by decide) (by decide))
  apply h.start.view.after
  intro i hi
  rw [Spend.keyHashLength size] at hi
  have gap {base : Word} {k : Nat} (apart : DisjointRead base k (helperSP + 48) 25) :=
    apart.field i 1 hi
  have agree := (ret.frame _ _ (gap (separate (by decide) (by decide) (by decide)))
    (gap (separate (by decide) (by decide) (by decide)))).trans
      (start _ _ (gap (separate (by decide) (by decide) (by decide))))
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at agree
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) agree

/-- Both original operands survive the checked
nested return, as do the source bytes and executable images. -/
theorem ItemSignatureInsert.live
    (h : ItemSignatureInsert hash signature key array ptr address s t z)
    (ret : InsertReturn signature.length z out) :
    Source hash out.mem ∧
      ItemStack permissions live out.mem sp array 4 [(ptr, signature), (address, key)] := by
  refine ⟨h.source.after fun a n external => ret.frame _ _
    (external.2.storeField 3728 64 (by decide)) (external.2.storeField 3960 32 (by decide)),
    ?_⟩
  apply h.stack.after
  · apply h.stack.header.after
    intro i hi
    exact ret.frame _ _
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead (insertSP - 8) 64 (sp + 1984#64) 24).field i _ hi)
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead (helperSP + 80) 32 (sp + 1984#64) 24).field i _ hi)
  intro a n away
  exact ret.frame _ _ (away _ _ (held (by decide))) (away _ _ (held (by decide)))

/-- An actual insertion from a matching key-hash call through the
first return to the CScript signature builder. -/
structure ItemSignatureMarker (hash signature key : List UInt8) (array ptr address : Word)
    (s t z out : State) : Prop where
  /-- The same caller path selected and measured these two input vectors. -/
  start : ItemSignatureInsert hash signature key array ptr address s t z
  /-- A checked insertion and zero-length transfer returned to the original caller. -/
  returned : InsertReturn signature.length z out
  /-- The linked signature builder remains mapped. -/
  image : Mapped coreAMD64BuildSignatureScriptBase coreAMD64BuildSignatureScript out.mem
  /-- The builder retains the output and input objects in RBX and RBP. -/
  args : out.regs 3 = helperSP + 80 ∧ out.regs 5 = array
  /-- The direct output contains a single byte. -/
  storage : Core.Storage out.mem (helperSP + 80) (helperSP + 80) 1
  /-- The inserted byte starts the independent push of the whole signature. -/
  marker : ∃ op extra, Core.ScriptRange out.mem (helperSP + 80) (helperSP + 81) [op] ∧
    Spend.signatureHeader signature = op :: extra ∧
    Script.pushEncoding signature = op :: (extra ++ signature) ∧
    Script.Token.read op (extra ++ signature) = some (⟨op, signature⟩, [])
  /-- The preceding inline scriptCode still holds all 25 original bytes. -/
  locking : Core.Storage out.mem (helperSP + 48) (helperSP + 48) 25 ∧
    Core.ScriptRange out.mem (helperSP + 48) (helperSP + 73)
      (Script.payToPubKeyHashScript hash)
  /-- The original caller, script and linked text remain live. -/
  source : Source hash out.mem
  /-- Both original payloads and their vector headers survive. -/
  stack : ItemStack permissions live out.mem sp array 4 [(ptr, signature), (address, key)]

/-- The marker insertion returns to the selected link with its one
byte, the original operands and the inline locking program. -/
theorem ItemSignatureInsert.complete
    (h : ItemSignatureInsert hash signature key array ptr address s t z)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    ∃ out, ItemSignatureMarker hash signature key array ptr address s t z out := by
  obtain ⟨out, ret⟩ := h.resume size
  obtain ⟨src, stack⟩ := h.live ret
  obtain ⟨storage, marker⟩ := h.one ret bound
  exact ⟨out, h, ret, src.builderCode size,
    ⟨(ret.kept 3 (by decide)).trans (h.called.retained.1.trans h.start.path.args.1),
      (ret.kept 5 (by decide)).trans (h.called.retained.2.trans h.start.arg)⟩,
    storage, marker, h.locking ret size, src, stack⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
