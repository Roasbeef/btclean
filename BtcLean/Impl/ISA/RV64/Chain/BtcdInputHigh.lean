import BtcLean.Impl.ISA.RV64.Chain.BtcdInputErrors

/-!
  # The error of an output sum that is too high in btcd on RV64

  Checked claims:
  * `inputError_high`: the function returns a RuleError if the outputs have a larger sum than the
    inputs.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {u : Nat → Word} {start : Memory}
  {ws hs : List (Word × Nat)} {cost depth k height n i : Nat} {p : Word} {bs : List Word}
  {txs : List Tx} {tx : Tx} {t : CoinTable} {claim : (Nat → Word) → Memory → Prop}

set_option maxRecDepth 65536 in
/-- The outputs have a larger sum than the inputs. -/
theorem inputError_high (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (one : bs[i]? = some (u 10)) (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31)
    (deep : G.deep + 240 ≤ depth) (cheap : idCost G tx + 4 * G.fee ≤ k)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551280#64, 336))
    (away : Separate (inputWrites (u 2)) [(u 12, 8)]) (link : (u 1).toNat % 2 = 0)
    (thread' : u 27 = G.thread) :
    InputError G S V u start ws cost depth k height p bs txs hs t n 0x2f6492#64
      (fun q _ => q 10 = u 10) claim := by
  intro q heap new state kept top thread at10 finish
  obtain ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, now, pool,
    coins⟩ := state
  obtain ⟨back, tx_, number, view, params, map⟩ := kept
  delta inputWrites inputHolds at *
  obtain ⟨clear, clear', -⟩ := away
  simp only [List.cons_append, List.nil_append] at clear clear'
  have rt := lib.rt
  have type : Within S.I (0x51b560#64, 48) := gl.types.ruleError.own
  have size : readLE S.start 0x51b560#64 8 = 24#64 := gl.types.ruleError.read 0 8 24 (by decide)
  have still := now.world.still
  have skirts := now.skirts
  have none : Pool G S ⟨u 2, ws, cost, start⟩ (u 2 + 18446744073709551280#64)
    [(u 2 + 18446744073709551280#64, 336), (u 2 + 8#64, 32), (u 12, 8)] [] heap :=
      ⟨nofun, nofun, nofun, nofun⟩
  go_run
  refine leads_coinId (i := i) (tx := tx) lib.maps now pool none (fun _ _ _ => nofun)
    (coins.same lib.maps fun s mem => pool.same
      (w := [(u 2 + 18446744073709551280#64, 336)]) ?_ ?_ s mem) rt
    lib.msg gl.types gl.types' jumps merkle sizes ?_ two small ?_ ?_ ?_ ?_ deep ?_ ?_ ?_ (by omega)
    ?_ ?next
  case next =>
    clear pool coins none
    go_next y mid ⟨-, -, ⟨hs', coins, pool, -, more, mem⟩, shown', value⟩
    have was := pool
    have able := now.able
    clear value
    go_run
    go_keep pool rt.convT64 _ _ _ with q₁ heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
    replace pool := pool.cons_unseen was able (by region) unseen₁
    have first := bytes
    clear was able bytes
    have was := pool
    have able := now.able
    go_run
    go_keep pool rt.convT64 _ _ _ with q₂ heap ⟨some₂, held₂, unseen₂, box₂, value₂⟩
    replace pool := pool.cons_unseen was able (by region) unseen₂
    replace first := same_all first bytes
    clear was able bytes
    have was := pool
    have able := now.able
    go_run
    refine leads_printIn (j := 3) (qs := [(q₁ 10, 8), (q₂ 10, 8)]) lib.errors now pool mem
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?few ?shown ?_ ?_ ?args ?rest
    case few => decide
    case shown =>
      simp only [↓readPut]
      change Shown G.p.readable 8 (_, 48)
      region
    case args =>
      intro i lt
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      all_goals simp only [↓readPut, Nat.mul_zero, Nat.zero_add, BitVec.add_zero,
        Nat.mul_one, Nat.reduceAdd, Nat.reduceMul, List.cons_append, List.nil_append]
      all_goals simp only [readMemory]
      · exact .plain (.hashPointer shown' (by region))
      all_goals exact .plain (.number _ 8 (by decide) (by region) (by region))
    case rest =>
      go_next q₃ heap ⟨pool, bytes, short, made', text⟩
      replace pool := pool.cons_stores was able (by region) made'
      replace first := same_all first bytes
      clear was able bytes
      go_run
      go_keep pool rt.convT _ _ _ 24 8 with v last ⟨fresh', error, copy'⟩
      go_run
      go_return
      exact finish _ _ hs' (by simp only [↓readPut])
        (coins.same lib.maps (same_all first bytes))
        fun s one => (more s one).last (pool.held s one)
    all_goals go_side
  all_goals go_side

end BtcLean.Impl.ISA.RV64.Chain
