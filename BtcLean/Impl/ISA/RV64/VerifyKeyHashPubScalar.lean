import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubSecond

/-!
  # The two RV64 DER scalar copy calls

  Each call uses the same memcpy stub. Its saved link selects
  one source range and one half of the 64-byte temporary array.

  Checked claims:
  * Both calls reach the scoped service with disjoint readable and writable ranges.
  * Each reply copies exactly 32 bytes and preserves the nonvolatile registers.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {script signature key : List UInt8} {s t u v w : State} {digest : Hash256}

open BtcLean.Secp256k1
open Core.SecpParse (KeyResult keyResult keyCode keyOutput keyOutput_length ZeroResult zero)
open VerifySequenceFixture (readable writable executable)

variable {encode : Point → Vector UInt8 64} {output : List UInt8} {code : Nat}

open Core.SequencePool (signatureBuffer)
variable {a b c out : State}

open Core.SecpParse (Pair32 CompactResult compactCode compactOutput)
open VerifySequencePool (respond move)
open BtcLean.Impl.ISA.TokenizerImages

variable {left right body : List UInt8} {p z y x d e f g : State}

variable {second : Bool}

/-- The right field starts after the second INTEGER header. -/
def scalarSource (second : Bool) : Word :=
  if second then signatureBuffer + 38 else signatureBuffer + 4

/-- The destination is the corresponding half of the compact input. -/
def scalarTarget (second : Bool) : Word :=
  if second then derInput + 32 else derInput

/-- Each call resumes at the instruction after its own JALR. -/
def scalarLink (second : Bool) : Word :=
  coreRV64ParseDerLaxBase + if second then 550 else 316

/-- The request fixes the link, caller frame, byte ranges and length. -/
def ScalarArgs (second : Bool) (q : Nat → Word) : Prop :=
  q 1 = scalarLink second ∧ q 2 = derFrame ∧ q 10 = scalarTarget second ∧
  q 11 = scalarSource second ∧ q 12 = 32

/-- The two concrete links and their arguments select the copy response. -/
theorem ScalarArgs.reply (args : ScalarArgs second s.regs) (pc : s.pc = 0x5700) :
    respond s = some (move s) := by
  obtain ⟨link, top, dst, src, count⟩ := args
  rw [respond, pc, link, top, dst, src, count]
  cases second <;> rfl

/-- The linked stub and its service copy the reached source snapshot. -/
structure ScalarMoved (second : Bool) (s t : State) : Prop where
  /-- The stub jumps to the resolved entry with the checked arguments. -/
  path : ∃ call, CheckedTrace permissions s call ∧ call.pc = 0x5700 ∧
    ScalarArgs second call.regs ∧ call.mem = s.mem ∧ respond call = some t
  /-- The copy uses an aligned stack and disjoint, accessible ranges. -/
  safe : derFrame.toNat % 16 = 0 ∧ Span permissions.readable (scalarSource second) 32 ∧
    Span permissions.writable (scalarTarget second) 32 ∧
    DisjointRead (scalarTarget second) 32 (scalarSource second) 32
  /-- The return PC is the saved link of this invocation. -/
  pc : t.pc = scalarLink second
  /-- The copy preserves the caller's nonvolatile registers. -/
  kept : ParserKept s.regs t.regs
  /-- Only the selected destination changes and receives the 32 source bytes. -/
  copied : Core.Copy.Prefix s.mem t.mem (scalarSource second) (scalarTarget second) 32 32

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The measured call reaches memcpy with the same arguments and returns
with all 32 bytes copied from the selected integer. -/
theorem ScalarArgs.invoke (args : ScalarArgs second s.regs)
    (pc : s.pc = coreRV64MemcpyPLTBase) (image : ScriptImage script s.mem)
    (size : script.length ≤ 10000) : ∃ t, ScalarMoved second s t := by
  obtain ⟨call, path, entry, mem, kept⟩ := image.memcpy size s.regs
  rw [← pc] at path
  have reached : ScalarArgs second call.regs := by
    simpa (disch := decide) only [ScalarArgs, kept] using args
  have copy := movePrefix (width := 32) call reached.2.2.2.2 (by decide)
  rw [reached.2.2.1, reached.2.2.2.1, mem] at copy
  refine ⟨move call, ⟨call, path, entry, reached, mem, reached.reply entry⟩,
    ⟨by decide, ?_, ?_, ?_⟩, reached.1, ?_, copy⟩
  · exact (poolSpan (by cases second <;> decide)).mono fun _ live => live.1
  · exact writable (by cases second <;> decide) (by cases second <;> decide)
  · exact away (by cases second <;> decide)
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    exact kept j (by omega) (by omega)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
