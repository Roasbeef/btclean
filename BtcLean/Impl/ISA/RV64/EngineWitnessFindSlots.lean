import BtcLean.Impl.ISA.RV64.EngineWitnessFindReply

/-!
  # The preserved RV64 deletion slots

  Checked claims:
  * The caller's return and the actual deletion link occupy
    different words.
  * The three script words and two pattern words name the
    original slices after every permitted allocation response.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

variable {y b d z r x j k l : State} {bytes : List UInt8}
variable {sp buf : Word} {n : Nat} {scratch : Memory}

variable {f g c e : State} {idx len : Nat}

/-- Both return links and the live portions of both headers occupy
their actual RV64 stack words throughout the scan. -/
def FindSlots (n : Nat) (m : Memory) : Prop :=
  readLE m findSP 8 = btcdRV64RemoveSignatureBase + 84 ∧
  readLE m patternEntrySP 8 = btcdRV64BaseSigVerifierVerifyBase + 54 ∧
  readLE m (findSP + 128) 8 = 0x9000 ∧
  readLE m (findSP + 136) 8 = 25 ∧
  readLE m (findSP + 144) 8 = 25 ∧
  readLE m (findSP + 152) 8 = patternPtr ∧
  readLE m (findSP + 160) 8 = word n

/-- All seven saved words survive the complete response, even with
arbitrary scratch bytes below the deletion frame. -/
theorem FindAllocation.slots (grant : FindAllocation scratch g u) (ask : FindRequest f g)
    (find : PatternFind h bytes z f) (result : PatternOutput j bytes y z) :
    FindSlots (Script.pushEncoding bytes).length u.mem := by
  have kept {p : Word} (lo : findSP.toNat ≤ p.toNat)
      (hi : p.toNat + 8 ≤ deletionPtr.toNat) :
      readLE u.mem p 8 = readLE g.mem p 8 :=
    grant.caller.2.2.2.read (bufferCaller (by decide) lo hi)
  have outer : readLE f.mem patternEntrySP 8 = btcdRV64BaseSigVerifierVerifyBase + 54 := by
    rw [find.mem, result.outer]
  unfold FindSlots
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [kept (by decide) (by decide), ask.mem, findSaved, show findSP + 0 = findSP by decide]
    repeat' first
      | rw [Scan.read_eight]
      | rw [DisjointRead.read_store]
      | exact separate (by decide) (by decide) (by decide)
  all_goals first | exact outer | exact find.link | exact find.program.1 |
    exact find.program.2.1 | exact find.program.2.2 | exact find.pattern.1 |
    exact find.pattern.2.1

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
