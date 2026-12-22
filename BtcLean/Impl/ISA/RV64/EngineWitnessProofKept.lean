import BtcLean.Impl.ISA.RV64.EngineWitnessProofExit

/-!
  # Preserving the RV64 CHECKSIG caller during verification

  Checked claims:
  * Deletion, signing and both dispatch calls preserve the original engine.
  * The scoped crypto reply preserves the prior stack and both callers.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

/-- The original caller's readable region excludes every signature
scratch area and both later backing arrays. -/
theorem ProofAt.retainedOf {msgBytes : List UInt8} (state : ProofAt j c g)
    (ret : VerifierDigest u c msgBytes)
    (entry : LegacyHashAt m body i h code method j t u)
    (rem : RemovalResult h code j s t) : SigRetained j.mem g.mem := by
  obtain ⟨_, _, dispatch, route, invoke⟩ := state.path
  have locals := SigLocals.frame (invoke.frame dispatch route) (by decide) (by decide)
  refine SigRetained.trans (heap := c.mem) ?_ locals.retained
  intro x n held gap
  cases n with
  | zero => rfl
  | succ n =>
    have lim := held.1
    have top := held.2 n (by omega)
    unfold prior at top
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at top
    by_cases lo : x.toNat < 0x7000
    · have fit : x.toNat + (n + 1) ≤ 0x7000 := by
        by_contra! above
        have bad := gap (0x7000 - x.toNat) (by omega)
        have ptr : x + BitVec.ofNat 64 (0x7000 - x.toNat) = (0x7000 : Word) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]
          change _ = 0x7000
          omega
        rw [ptr, BitVec.sub_self] at bad
        exact (by decide : ¬issueScratch + 1024 ≤ (0 : Word).toNat) bad
      have late := ret.kept
      rw [entry.mem] at late
      exact (rem.kept.trans late) _ _ (low fit)
        (separate (by decide) lim (.inr (le_trans fit (by decide))))
    have bottom := gap 0 (by omega)
    rw [BitVec.add_zero, BitVec.toNat_sub_of_le (by exact Nat.le_of_not_lt lo)] at bottom
    have pos : (removalSP + 56).toNat ≤ 0x7000 + (issueScratch + 1024) := by decide
    apply state.upper
    · exact le_trans pos (by change _ ≤ x.toNat - 0x7000 at bottom; omega)
    exact le_trans (by omega) (by decide : (window 2).toNat ≤ patternPtr.toNat)

/-- On missing-output SINGLE, the original caller's readable region excludes every signature
scratch area and both later backing arrays. -/
theorem ProofAt.retained (state : ProofAt j c g)
    (ret : SingleReturned u b c) (entry : LegacyHashAt m body i h code method j t u)
    (rem : RemovalResult h code j s t) : SigRetained j.mem g.mem :=
  state.retainedOf ret.verifier entry rem

/-- Caller storage above the verification frames retains both script
headers, dispatch and engine fields. -/
theorem SigOrigin.afterProofWith {bits : Word} (outer : SigOrigin a j bits)
    (keep : SigRetained j.mem g.mem) :
    SigOrigin a g bits := by
  refine ⟨outer.kept.trans keep.kept, outer.higher.trans ?_, ?_, ?_, ?_, ?_⟩
  · intro x n held gap _
    exact keep _ _ held (fun z hz => le_trans (by decide) (gap z hz))
  all_goals
    simp (disch := decide) only [SliceAt, keep.read]
  · exact outer.dispatch
  · exact outer.header
  · exact outer.legacy
  exact outer.flags

/-- The original caller retains the clear flag word. -/
theorem SigOrigin.afterProof (outer : SigOrigin a j) (keep : SigRetained j.mem g.mem) :
    SigOrigin a g :=
  outer.afterProofWith keep

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
