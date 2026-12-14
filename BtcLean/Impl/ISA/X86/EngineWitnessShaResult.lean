import BtcLean.Impl.ISA.X86.EngineWitnessShaAnswer

/-!
  # The selected x86-64 key after a modeled SHA-256 call

  Checked claims:
  * Every scratch choice yields the exact SHA-256 input digest at
    Hash160 +48, with the caller links and both scriptSig items intact.
  * The model computes the digest from the reached input memory.
    Correctness of the linked SHA implementation remains separate.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

variable {t u back : State}

/-- The live Hash160 frame follows the three spilled argument words.
The caller retains both stack entries and the allocated result. -/
def AfterSha (m : Memory) (sig : List UInt8) (signature key : Script.Token)
    (u back : State) : Prop :=
  ShaAnswer key u back ∧ HashLive m back.mem sig signature key ∧
    back.regs 5 = hashFrame + 280 ∧ back.regs 14 = 0x6000 ∧ back.fsBase = 0 ∧
    back.regs 46 = 0 ∧ back.regs 47 = 0 ∧
    readLE back.mem (hashFrame + 280) 8 = hashFrame + 392 ∧
    readLE back.mem (hashFrame + 288) 8 = btcdAMD64OpcodeHash160Base + 103 ∧
    readLE back.mem (hashFrame + 320) 8 = u.regs 0 ∧
    readLE back.mem (hashFrame + 384) 8 = window 4 ∧
    ∀ j : Nat, j < 20 → back.mem (hashFrame + 296 + word j) = 0

/-- Any response of the specified primitive preserves the caller's
live frame and stack contents, with no restriction on private scratch. -/
theorem ShaAt.finish (run : ShaAt m i sig h signature key u)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (reply : ShaReturned u back) : AfterSha m sig signature key u back := by
  obtain ⟨_, _, call⟩ := run.1
  have response := run.answer reply
  have kept := run.2.1.afterStack src (by decide) (by decide) response.effect
  obtain ⟨_, _, bp, thread, tls, lo, hi, _⟩ := response.abi
  have same (a : Word) (lower : 0x7000 + (shaScratch (hashFrame + 160) + 64) ≤ a.toNat)
      (fit : a.toNat + 8 ≤ 2^64) :=
    response.effect a 8 (separate (by decide) fit (.inl lower))
  have gap : DisjointRead 0x7000 (shaScratch (hashFrame + 160) + 64) (hashFrame + 296) 20 :=
    separate (by decide) (by decide) (by decide)
  exact ⟨response, kept, bp.trans call.base, thread.trans call.thread.1, tls.trans call.thread.2,
    lo.trans call.zero.1, hi.trans call.zero.2,
    (same _ (by decide) (by decide)).trans call.saved,
    (same _ (by decide) (by decide)).trans call.outer,
    (same _ (by decide) (by decide)).trans call.spill,
    (same _ (by decide) (by decide)).trans call.result,
    fun j hj => (response.effect.byte gap hj).trans (call.cleared j hj)⟩

/-- The concrete caller reaches the primitive once. Every choice of
callee scratch gives the digest of the same selected key. -/
def ShaResult (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  let m := DigestLayout.memory i count sig (Script.payToPubKeyHashScript h)
  ∃ u, ShaAt m i sig h signature key u ∧ ShaRequest u ∧
    ∀ scratch, ∃ back, shaReply scratch u = some back ∧ AfterSha m sig signature key u back

/-- The checked SHA call and explicit service return to Hash160 with
the exact 32-byte digest for any permitted two-push scriptSig. -/
theorem sha256Reply (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    ShaResult i count sig h signature key := by
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have pkSmall := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have ok := DigestLayout.ordered valid fit small pkSmall
  have src := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlocking ok) unlock.parses small
  obtain ⟨u, run⟩ := sha256 valid fit unlock size
  refine ⟨u, run, run.request, ?_⟩
  intro scratch
  have yes := run.accept scratch
  exact ⟨_, yes, run.finish src ⟨scratch, yes⟩⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
