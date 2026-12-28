import BtcLean.Impl.ISA.X86.Chain.BtcdInputErrors

/-!
  # The error of an output sum that is too high in btcd on x86-64

  Checked claims:
  * `inputError_high`: the function returns a RuleError if the outputs have a larger sum than the
    inputs.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinMapView Given Pool same_all)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {u : Nat → Word} {start : Memory}
  {ws hs : List (Word × Nat)} {cost depth k height n i : Nat} {p : Word} {bs : List Word}
  {txs : List Tx} {tx : Tx} {t : CoinTable} {claim : (Nat → Word) → Memory → Prop}
  {g₀ : Flags} {fs : Word} {D : Nat}

set_option maxRecDepth 65536 in
/-- The outputs have a larger sum than the inputs. -/
theorem inputError_high (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (one : bs[i]? = some (u 0)) (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31)
    (deep : G.deep + 248 ≤ depth) (cheap : idCost G tx + 4 * G.fee ≤ k)
    (ready : Ready G S u start [(u 4 + 8#64, 32)] [(u 1, 8)] D cost) (big : 344 ≤ D) :
    InputError G S V u g₀ start fs ws cost depth k height p bs txs hs t n 0x7cc589#64
      (fun q _ => q 0 = u 0) claim := by
  intro q g heap new state kept mid at0 finish
  obtain ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now, pool, coins⟩ := state
  obtain ⟨tx_, number, view, params, map⟩ := kept
  delta inputWrites inputHolds at *
  have rt := lib.rt
  have type : Within S.I (0xa4fc60#64, 48) := gl.types.ruleError.own
  have size : readLE S.start 0xa4fc60#64 8 = 24#64 := gl.types.ruleError.read 0 8 24 (by decide)
  xgo_resume 336
  have none : Pool G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551272#64)
    [(u 4 + 18446744073709551272#64, 344), (u 4 + 8#64, 32), (u 4, 8), (u 1, 8)] [] heap :=
      ⟨nofun, nofun, nofun, nofun⟩
  xgo_run
  refine leads_coinId (i := i) (tx := tx) lib.maps now pool none (fun _ _ _ => nofun)
    (coins.same lib.maps fun s mem => pool.same
      (w := [(u 4 + 18446744073709551272#64, 344)]) ?_ ?_ s mem) rt
    lib.msg gl.types gl.types' merkle sizes ?_ two small ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ deep
    ?_ ?_ ?_ ?_ (by omega) ?_ ?next
  case next =>
    clear pool coins none
    xgo_next y mid ⟨-, -, ⟨hs', coins, pool, -, more, mem⟩, shown', value⟩
    have was := pool
    have able := now.able
    clear value
    xgo_run
    xgo_keep pool rt.convT64 _ _ _ _ _ with q₁ heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
    replace pool := pool.cons_unseen was able (by region) unseen₁
    have first := bytes
    clear was able bytes
    have was := pool
    have able := now.able
    xgo_run
    xgo_keep pool rt.convT64 _ _ _ _ _ with q₂ heap ⟨some₂, held₂, unseen₂, box₂, value₂⟩
    replace pool := pool.cons_unseen was able (by region) unseen₂
    replace first := same_all first bytes
    clear was able bytes
    have was := pool
    have able := now.able
    xgo_run
    refine leads_printIn (j := 3) (qs := [(q₁ 0, 8), (q₂ 0, 8)]) lib.errors now pool mem
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?few ?shown ?_ ?_ ?args ?rest
    case few => decide
    case shown =>
      simp only [↓readPut]
      change Shown (reads G.p) 8 (_, 48)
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
      xgo_next q₃ heap ⟨pool, bytes, short, made', text⟩
      replace pool := pool.cons_stores was able (by region) made'
      replace first := same_all first bytes
      clear was able bytes
      xgo_run
      xgo_keep pool rt.convT _ _ _ _ _ 24 8 with v last ⟨fresh', error, copy'⟩
      xgo_run
      xgo_return
      exact finish _ _ hs' (by simp only [↓readPut])
        (coins.same lib.maps (same_all first bytes))
        fun s one => (more s one).last (pool.held s one)
    all_goals xgo_side
  all_goals xgo_side

end BtcLean.Impl.ISA.X86.Chain
