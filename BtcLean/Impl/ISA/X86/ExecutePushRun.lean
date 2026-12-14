import BtcLean.Impl.ISA.X86.ExecutePushVerdict

/-!
  # Executing an entire sequence of data pushes on x86-64 btcd

  An empty scriptSig selects the locking script at Execute entry.
  Every push reuses the main allocation supplied by NewEngine.

  Checked claims:
  * The constructor's returned state reaches Execute's public RET
    with the verdict of the original nonempty push sequence.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {sp fs vm g data : Word}
  {bytes rest : List UInt8} {pos cap : Nat} {token : Script.Token} {s t u : State}
  {ordinal count : Word} {f : Flags}

open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {live : Word → Prop} {old pair script len sigCap capacity main alt ra : Word}
  {respond : State → Option State}

variable {bp index : Word} {w : State} {d slots : Nat}

variable {tokens prior more : List Script.Token}

open BtcLean.Impl.ISA.RV64.Execute (Plain completedStep completedStep_framed)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)

variable {protect : Word → Prop} {heap : Memory} {buf : Word} {pk : List UInt8}

/-- The checked Execute entry on an empty unlocking script reads, pushes
and tests the whole locking sequence and returns its Script verdict. -/
theorem executePushVerdict
    (ret : Returned p live respond old fs vm pair main alt r f m script 0 sigCap s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) (r 0) (r 1) bytes)
    (code : DispatchImages p live old m)
    (stack : r 4 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (size : r 3 = word bytes.length)
    (nonempty : 0 < bytes.length) (bound : bytes.length ≤ 10000)
    (seq : Spend.PushSequence bytes tokens) (depth : tokens.length ≤ 1000)
    (drop : DropImages p live old m) (checks : CheckImages p live old m)
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (link : ra.toNat < 2 ^ 47)
    (calls : PushSequenceCalls p live respond m old fs vm main (r 5) ra (r 14)
      (invoke s ra) tokens.length) :
    PushSequenceReturn p live respond m old fs vm (r 5) ra (r 14) (invoke s ra)
      tokens.length (Spend.pushTruth tokens) := by
  obtain ⟨_, _, trace, control, done⟩ :=
    executePushSequenceWith ret env images image ctx code stack free apart outside
      (by simp) (by simpa using size) (by simp) nonempty bound seq depth ra
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, h⟩ := ret
  simp only [↓reduceIte] at done
  exact done.finish trace control h env images image ctx clear free outside drop checks
    clean bound depth link calls

end BtcLean.Impl.ISA.X86.Execute
