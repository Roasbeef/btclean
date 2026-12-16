import BtcLean.Impl.ISA.X86.VerifyUnlockInputPoint

/-!
  # Writing a length inside the input loop

  Both the signing script and an empty script use the same
  CompactSize helper. Its own local stores stay below the caller.

  Checked claims:
  * A checked length call returns to its own link with the same
    cursor, caller frame and signing prefix extended by the count.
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

variable {link : Word}

/-- The actual caller reaches the count helper, which writes the measured
length and returns to the supplied link in that caller. -/
def InputLength (s call out : State) (link : Word) (n : Nat) (bytes : List UInt8)
    (first second : Memory) : Prop :=
  CheckedTrace permissions s call ∧ readLE call.mem writerLink 8 = link ∧
    CompactRun call out n bytes first second ∧ InputFrame s.mem call.mem

/-- The linked length write keeps the selection and cursor. The saved
return address and all other disjoint caller bytes survive the helper. -/
theorem InputCursor.compact (h : InputCursor body i coin hash signature j bytes s)
    (path : CheckedTrace permissions s call)
    (pc : call.pc = coreAMD64WriteCompactSizeBase) (fs : call.fsBase = s.fsBase)
    (top : call.regs 4 = writerLink) (back : readLE call.mem writerLink 8 = link)
    (canonical : link.toNat < 2 ^ 47)
    (receiver : call.regs 7 = writerContext) (count : call.regs 6 = word n)
    (regs : call.regs 15 = transaction ∧ call.regs 14 = word j ∧
      call.regs 3 = scriptCode ∧ call.regs 13 = writerContext)
    (frame : InputFrame s.mem call.mem)
    (below : Scan.Framed s.mem call.mem writerLink 632)
    (bound : n ≤ 2 ^ 15) (fits : bytes.length + 3 < 2 ^ 64) (first second : Memory) :
    ∃ out, InputLength s call out link n bytes first second ∧ out.pc = link ∧
      CompactFrame call.mem out.mem ∧
      InputCursor body i coin hash signature j (bytes ++ CompactSize.encode (UInt64.ofNat n))
        out := by
  obtain ⟨_, _, _, _, _, tls, df⟩ := h.regs
  have entry : CompactEntry call n bytes :=
    ⟨h.source.writers.after frame.span, pc,
      ⟨top, by change (readLE call.mem writerLink 8).toNat < 2 ^ 47; rwa [back]⟩,
      ⟨fs.trans tls, path.direction.trans df⟩, ⟨receiver, count⟩,
      ⟨bound.trans (by decide), by rw [ite_eq_left (show n < 65536 by omega)]; exact fits⟩,
      h.stream.after below (separate (by decide) (by decide) (by decide))⟩
  obtain ⟨out, run⟩ := entry.run first second
  obtain ⟨last, exit⟩ := run.exit
  obtain ⟨a, b, c, d⟩ := regs
  obtain ⟨bx, _, _, r13, r14, r15⟩ := exit.kept
  exact ⟨out, ⟨path, back, run, frame⟩, exit.caller.1.trans back, exit.frame,
    h.after (frame.trans (InputFrame.compact exit.frame))
      ⟨exit.caller.2, r15.trans a, r14.trans b, bx.trans c, r13.trans d, exit.thread⟩
      exit.data⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
