import BtcLean.Impl.ISA.RV64.Chain.BlockContextLibs
import BtcLean.Impl.ISA.RV64.Chain.BlockContextOutcome
import BtcLean.Impl.ISA.RV64.Chain.BlockPasses
import BtcLean.Impl.ISA.RV64.Chain.BtcdCheckpoints
import BtcLean.Impl.ISA.RV64.Chain.ContextVerdict
import BtcLean.Impl.ISA.RV64.Chain.Go.Boxes
import BtcLean.Impl.ISA.RV64.Chain.Go.CoinView
import BtcLean.Impl.ISA.RV64.Chain.Go.Deployment
import BtcLean.Impl.ISA.RV64.Chain.Go.NetworkAt
import BtcLean.Impl.ISA.RV64.Chain.Go.VersionsAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Unsigned

/-!
  # What btcd's checkBlockContext needs in a run of maybeAcceptBlock

  Checked claims:
  * `BlockPasses.of_context`: without an error, the block passes both checks.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockRules
open BtcLean.Consensus BtcLean.Consensus.Pow
open Go

/-- The BlockChain at `b` has the parameters of the network, and the new block comes behind the
node `p` with the headers `l`. The BlockChain remembers a checkpoint in the words `w₁` and `w₂`. -/
structure ContextGiven (G : Program) (C : CoinView) (S : Given) (b p : Word)
    (l : List BlockHeader) (w₁ w₂ : Word) (good : Nat → Hash256 → Bool)
    (last : Option Nat → Prop) : Prop where
  /-- The libraries. -/
  libs : BlockContextLibs G S
  /-- The logger. -/
  logger : ∃ t o f, Logger G S 0xa87720#64 t o f
  /-- The deployment of relative lock times. -/
  delay : Deployment G S b p 2#64 (C.params.scriptFlags.checkSequenceVerifyHeight ≤ l.length)
  /-- The deployment of witnesses. -/
  witness : Deployment G S b p 3#64 (C.params.scriptFlags.segwitHeight ≤ l.length)
  /-- No input is at the address zero. -/
  null : ¬S.I 0#64
  /-- The parameters of the proof of work. -/
  net : NetworkAt G S b C.pow
  /-- The network has no signet challenge. -/
  unsigned : Unsigned G S b
  /-- The heights of the version rules. -/
  versions : VersionsAt S (readLE S.start (b + 48#64) 8) (headerParams C.pow C.params).version
  /-- The checkpoints. -/
  checks : Checkpoints G S b w₁ w₂ good last
  /-- There is a valid target. -/
  some : 0 < C.pow.powLimit
  /-- The new target fits. -/
  bounds : C.pow.RetargetArithmeticBounded
  /-- The headers have a target. -/
  valid : ∀ h ∈ l, (C.pow.deriveTarget h.bits).isSome
  /-- The target of a test network stays the same. -/
  fixed : C.pow.noRetargeting = true → ∀ h ∈ l, h.bits = C.pow.powLimitCompact

/-- The answer of checkBlockContext for the block `B` behind the state `s`. -/
abbrev ContextAnswer (C : CoinView) (s : ChainState) (B : BtcLean.Block)
    (good : Nat → Hash256 → Bool) (last : Option Nat → Prop) (error : Word) : Prop :=
  BlockContextOutcome (ContextVerdict (headerParams C.pow C.params) false false
    (.onTop s.headers B.header) (good s.height B.header.hash) last)
    (BodyContext B s.height (lockTimeCutoff C.params s.height s.headers B.header)
      C.params.bip34Height C.params.scriptFlags.segwitHeight) True error

variable {C : CoinView} {s : ChainState} {B : BtcLean.Block} {good : Nat → Hash256 → Bool}
  {last : Option Nat → Prop} {error : Word}

/-- Without an error, the block passes both checks. -/
theorem BlockPasses.of_context (work : powVerdict C.pow.powLimit B.header true = none)
    (body : BodyChecked B) (answer : ContextAnswer C s B good last error) (nil : error = 0#64) :
    BlockPasses C.pow C.params s B :=
  .of_answers (error := none) (first := 0#64)
    (times := fun _ => True) (by
    have now := SanityVerdict.time (times := fun _ => True) B.header.time.toNat work
      trivial
    rwa [ite_eq_right (by omega)] at now) ⟨fun _ => rfl, fun no =>
    absurd ⟨rfl, body⟩ no⟩ rfl answer nil

end BtcLean.Impl.ISA.RV64.Chain
