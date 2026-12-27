import BtcLean.Impl.ISA.RV64.Chain.BtcdInputErrors

/-!
  # The error of a young coinbase in btcd on RV64

  Checked claims:
  * `inputError_young`: the function returns a RuleError if a coinbase is not old enough.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {u : Nat → Word} {start : Memory}
  {ws hs : List (Word × Nat)} {cost depth k height n : Nat} {p : Word} {bs : List Word}
  {txs : List Tx} {t : CoinTable} {claim : (Nat → Word) → Memory → Prop}

/-- The frame has a pointer to the outpoint of the input. -/
def InputPlace (G : Program) (S : Given) (x : Word) (heap : Memory) : Prop :=
  Shown G.p.readable 8 (readLE heap (x + 18446744073709551408#64) 8, 36) ∧
    Within S.I (readLE heap (x + 18446744073709551408#64) 8, 36)

set_option maxRecDepth 65536 in
/-- A coinbase is not old enough. -/
theorem inputError_young (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (deep : G.deep ≤ depth) (cheap : 6 * G.fee ≤ k)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551280#64, 336))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 32))
    (away : Separate (inputWrites (u 2)) [(u 12, 8)]) (link : (u 1).toNat % 2 = 0)
    (thread' : u 27 = G.thread) :
    InputError G S V u start ws cost depth k height p bs txs hs t n 0x2f61ca#64
      (fun _ heap => InputPlace G S (u 2) heap) claim := by
  intro q heap new state kept top thread place finish
  obtain ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, now, pool,
    coins⟩ := state
  obtain ⟨back, tx, number, view, params, map⟩ := kept
  obtain ⟨shown, own⟩ := place
  delta inputWrites inputHolds at *
  obtain ⟨clear, clear', -⟩ := away
  simp only [List.cons_append, List.nil_append] at clear clear'
  have rt := lib.rt
  have type : Within S.I (0x51b560#64, 48) := gl.types.ruleError.own
  have size : readLE S.start 0x51b560#64 8 = 24#64 := gl.types.ruleError.read 0 8 24 (by decide)
  have type_ : Within S.I (0x51b7e0#64, 48) := gl.outPoint.own
  have size_ : readLE S.start 0x51b7e0#64 8 = 36#64 := gl.outPoint.read 0 8 36 (by decide)
  replace now := now.input own
  replace pool := pool.input own
  have still := now.world.still
  have skirts := now.skirts
  have flag := rt.flag
  have was := pool
  have able := now.able
  generalize o_ : readLE heap (u 2 + 18446744073709551408#64) 8 = o at *
  go_run
  go_keep pool rt.convTnoptr _ _ _ 36 4 with q₁ heap ⟨made, object, copy⟩
  replace pool := pool.cons_stores was able (by region) made
  have first := bytes
  clear was able bytes
  have was := pool
  have able := now.able
  go_run
  go_keep pool rt.convT32 _ _ _ with q₂ heap ⟨some₂, held₂, unseen₂, box₂, value₂⟩
  replace pool := pool.cons_unseen was able (by region) unseen₂
  replace first := same_all first bytes
  clear was able bytes
  have was := pool
  have able := now.able
  go_run
  go_keep pool rt.convT32 _ _ _ with q₃ heap ⟨some₃, held₃, unseen₃, box₃, value₃⟩
  replace pool := pool.cons_unseen was able (by region) unseen₃
  replace first := same_all first bytes
  clear was able bytes
  have was := pool
  have able := now.able
  go_run
  go_keep pool rt.convT32 _ _ _ with q₄ heap ⟨some₄, held₄, unseen₄, box₄, value₄⟩
  replace pool := pool.cons_unseen was able (by region) unseen₄
  replace first := same_all first bytes
  clear was able bytes
  have was := pool
  have able := now.able
  go_run
  go_keep pool lib.errors.sprintf _ _ _ [(q₁ 10, 36), (q₂ 10, 4), (q₃ 10, 4), (q₄ 10, 4)] 4
    with q₅ heap ⟨short, made', text⟩
  · change Shown G.p.readable 8 (_, 64)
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
  go_run
  go_keep pool rt.convT _ _ _ 24 8 with v heap ⟨fresh', error, copy'⟩
  go_run
  go_return
  exact finish _ _ hs (by simp only [↓readPut]) (coins.same lib.maps (same_all first bytes))
    (pool.fresh start)

end BtcLean.Impl.ISA.RV64.Chain
