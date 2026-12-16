import BtcLean.Impl.ISA.X86.VerifyUnlockInputSkip
import BtcLean.Impl.ISA.X86.VerifyUnlockInputTail

/-!
  # One complete unselected input

  The original outpoint and sequence come from the current input,
  while the empty script follows from comparison with the signing index.

  Checked claims:
  * The checked iteration appends the entire 41-byte record and
    moves to the next input or the output stage.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State}

/-- The unselected record consists of its outpoint, one zero byte and
its original sequence. Each of the four SHA calls has its own scratch. -/
def OtherInput (body : TxBody) (s out : State) (j : Nat) (bytes : List UInt8)
    (scratch : Fin 4 → Memory) : Prop :=
  ∃ x mid point empty, body.inputs.val[j]? = some x ∧
    PointWrites s mid point j bytes x (scratch 0) (scratch 1) ∧
    EmptyScriptPath point empty j (pointChunk bytes x) (scratch 2) ∧
    SequencePath body empty out j (pointChunk bytes x ++ [0]) x (scratch 3)

/-- A complete unselected iteration leaves the program counter at the
next input or the beginning of the output stage. -/
theorem OtherInput.site {work : Fin 4 → Memory} (h : OtherInput body s out j bytes work) :
    out.pc = inputSite body (j + 1) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, pc, _⟩ := h
  exact pc

/-- On this branch the independent signing serializer contributes
exactly one zero script byte and copies the original sequence. -/
theorem inputBytes_other (valid : i < body.inputs.val.length) (size : hash.length = 20)
    (active : j < body.inputs.val.length) (other : i ≠ j) :
    let x := body.inputs.val[j]
    inputBytes body i hash signature size (j + 1) =
      pointChunk (inputBytes body i hash signature size j) x ++ [0] ++ Codec.encode x.sequence := by
  intro x
  unfold inputBytes
  rw [Core.Legacy.recordPoint_step valid _ active, ite_eq_right (by simpa using Ne.symm other)]
  rw [List.append_nil]
  rfl

/-- The linked input loop executes one unselected record with an
independent scratch choice for each call, including the empty length. -/
theorem InputCursor.otherInput (size : hash.length = 20)
    (h : InputCursor body i coin hash signature j (inputBytes body i hash signature size j) s)
    (pc : s.pc = coreAMD64SignatureHashBase + 324) (active : j < body.inputs.val.length)
    (other : i ≠ j) (work : Fin 4 → Memory) :
    ∃ out, OtherInput body s out j (inputBytes body i hash signature size j) work ∧
      InputCursor body i coin hash signature (j + 1)
        (inputBytes body i hash signature size (j + 1)) out := by
  let prefixBytes := inputBytes body i hash signature size j
  let x := body.inputs.val[j]
  obtain ⟨mid, point, prior, here⟩ := h.point size pc active (work 0) (work 1)
  have fit : (pointChunk prefixBytes x).length + 3 < 2 ^ 64 := by
    have lim : prefixBytes.length ≤ 2 ^ 22 := Spend.SerializerInputs.bound h.source.limits size j
    rw [pointChunk, List.length_append, List.length_append, x.prevout.txid.property,
      show (Codec.encode x.prevout.vout).length = 4 from rfl]
    omega
  obtain ⟨empty, run, live⟩ := here.writeEmpty prior.pc prior.2.2 active other fit (work 2)
  have equal := inputBytes_other (signature := signature) h.source.valid size active other
  obtain ⟨out, test, done⟩ := live.finishInput size active run.pc run.offset equal.symm (work 3)
  exact ⟨out, ⟨x, mid, point, empty, List.getElem?_eq_getElem active, prior, run, test⟩, done⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
