import BtcLean.Impl.ISA.X86.Chain.BtcdInputErrors

/-!
  # The error of a young coinbase in btcd on x86-64

  Checked claims:
  * `inputError_young`: the function returns a RuleError if a coinbase is not old enough.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinMapView Given same_all)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {u : Nat → Word} {start : Memory}
  {ws hs : List (Word × Nat)} {cost depth k height n : Nat} {p : Word} {bs : List Word}
  {txs : List Tx} {t : CoinTable} {claim : (Nat → Word) → Memory → Prop}
  {g₀ : Flags} {fs : Word} {D : Nat}

/-- The frame has a pointer to the outpoint of the input. -/
def InputPlace (G : Program) (S : Given) (x : Word) (heap : Memory) : Prop :=
  Shown (reads G.p) 8 (readLE heap (x + 18446744073709551400#64) 8, 36) ∧
    Within S.I (readLE heap (x + 18446744073709551400#64) 8, 36)

set_option maxRecDepth 65536 in
/-- A coinbase is not old enough. -/
theorem inputError_young (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (deep : G.deep ≤ depth) (cheap : 6 * G.fee ≤ k)
    (ready : Ready G S u start [(u 4 + 8#64, 32)] [(u 1, 8)] D cost) (big : 344 ≤ D)
    (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 32)) :
    InputError G S V u g₀ start fs ws cost depth k height p bs txs hs t n 0x7c4b1b#64
      (fun _ => InputPlace G S (u 4)) claim := by
  intro q g heap new state kept mid place finish
  obtain ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now, pool, coins⟩ := state
  obtain ⟨tx, number, view, params, map⟩ := kept
  obtain ⟨shown, own⟩ := place
  delta inputWrites inputHolds at *
  have rt := lib.rt
  have type : Within S.I (0xa42ba0#64, 48) := gl.types.ruleError.own
  have size : readLE S.start 0xa42ba0#64 8 = 24#64 := gl.types.ruleError.read 0 8 24 (by decide)
  have type_ : Within S.I (0xa42e20#64, 48) := gl.outPoint.own
  have size_ : readLE S.start 0xa42e20#64 8 = 36#64 := gl.outPoint.read 0 8 36 (by decide)
  replace now := now.input own
  replace pool := pool.input own
  xgo_resume 336
  have flag := rt.flag
  have was := pool
  have able := now.able
  generalize o_ : readLE heap (u 4 + 18446744073709551400#64) 8 = o at *
  xgo_run
  xgo_keep pool rt.convTnoptr _ _ _ _ _ 36 4 with q₁ heap ⟨made, object, copy⟩
  replace pool := pool.cons_stores was able (by region) made
  have first := bytes
  clear was able bytes
  have was := pool
  have able := now.able
  xgo_run
  xgo_keep pool rt.convT32 _ _ _ _ _ with q₂ heap ⟨some₂, held₂, unseen₂, box₂, value₂⟩
  replace pool := pool.cons_unseen was able (by region) unseen₂
  replace first := same_all first bytes
  clear was able bytes
  have was := pool
  have able := now.able
  xgo_run
  xgo_keep pool rt.convT32 _ _ _ _ _ with q₃ heap ⟨some₃, held₃, unseen₃, box₃, value₃⟩
  replace pool := pool.cons_unseen was able (by region) unseen₃
  replace first := same_all first bytes
  clear was able bytes
  have was := pool
  have able := now.able
  xgo_run
  xgo_keep pool rt.convT32 _ _ _ _ _ with q₄ heap ⟨some₄, held₄, unseen₄, box₄, value₄⟩
  replace pool := pool.cons_unseen was able (by region) unseen₄
  replace first := same_all first bytes
  clear was able bytes
  have was := pool
  have able := now.able
  xgo_run
  xgo_keep pool lib.errors.sprintf _ _ _ _ _ [(q₁ 0, 36), (q₂ 0, 4), (q₃ 0, 4), (q₄ 0, 4)] 4
    with q₅ heap ⟨short, made', text⟩
  · change Shown (reads G.p) 8 (_, 64)
    region
  · intro i lt
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    all_goals simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero,
      Nat.mul_one, Nat.reduceAdd, Nat.reduceMul]
    · exact .outPoint (by region) (by region)
    all_goals exact .plain (.number _ 4 (by decide) (by region) (by region))
  replace pool := pool.cons_stores was able (by region) made'
  replace first := same_all first bytes
  clear was able bytes
  xgo_run
  xgo_keep pool rt.convT _ _ _ _ _ 24 8 with v heap ⟨fresh', error, copy'⟩
  xgo_run
  xgo_return
  exact finish _ _ hs (by simp only [↓readPut]) (coins.same lib.maps (same_all first bytes))
    (pool.fresh start)

end BtcLean.Impl.ISA.X86.Chain
