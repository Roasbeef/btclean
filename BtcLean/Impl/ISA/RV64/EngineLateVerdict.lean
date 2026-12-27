import BtcLean.Impl.ISA.RV64.EngineLateTaproot
import BtcLean.Impl.ISA.RV64.EngineRuns

/-!
  # The verdict for a witness program without cached hashes on RV64

  The caller passes nil for the cached hashes and a fetcher for the spent
  outputs. NewEngine finds a witness program and computes the hashes. Then the
  caller calls Execute on the returned engine.

  Checked claims:
  * For every witness program in the output script, Execute agrees with the full
    Script check. If a Taproot output has a witness, then the signed input must
    have a regular outpoint, because btcd computes the hashes for Taproot only
    then.
  * The same is so for every witness program inside P2SH.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute (invoke)
open BtcLean.Impl.ISA.RV64.Loop
open BtcLean.Impl.ISA.SigHashes (TapScript)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script
open BtcLean.Serialize

/-- NewEngine finds a witness program and computes the hashes for its caller. It returns an engine
and a nil error. After that Execute returns a nil error exactly if `verdict` holds, for every return
address. -/
def RunsLate (p : Permissions) (lib : Library) (live I : Word → Prop)
    (respond : State → Option State) (m : Memory) (r : Nat → Word) (old script len cap : Word)
    (verdict : Bool) : Prop :=
  ∃ hash g vm pair main alt w,
    Reached hash g p live respond old vm pair main alt r m script len cap w ∧
      Served p lib (fun t => ∃ x, x ≠ 0 ∧ Rested hash g I vm pair main alt r x m script len cap t ∧
        ∀ ra, Served p lib (Judged r old ra verdict) (invoke t ra)) w

variable {p : Permissions} {live I : Word → Prop} {respond : State → Option State}
  {rest : State → State → Prop} {S V E : Service} {H : GoHeap} {a : StackArea}
  {space i need fee spare depth cost inner e sum deep big below call most room ver : Nat}
  {m : Memory} {r : Nat → Word} {old wit method : Word} {sig pk redeem program : List UInt8}
  {lib : Library} {flags : Script.Flags} {items : List Item} {coins : List Coin} {tx : Tx}
  {input : TxIn} {coin : Coin} {answer : OutPoint → Option TxOut}
  {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i tx.body.inputs.val.length
    sig.length}

/-- A version 0 program is no Taproot output. -/
private theorem no_tap (found : witnessProgram? pk = some (0, program)) : ¬TapScript pk := by
  rintro ⟨key, size, rfl⟩
  simp [witnessProgram?, size] at found

/-- A P2SH output is no Taproot output. -/
private theorem hash_no_tap (lock : isPayToScriptHash pk = true) : ¬TapScript pk := by
  rintro ⟨key, size, rfl⟩
  simp [isPayToScriptHash] at lock

namespace EngineCaller

/-- For every witness program in the output script, NewEngine computes the hashes, and Execute
agrees with the full Script check. -/
theorem native_late
    (h : EngineCaller p live I respond rest S V E H a room m r old (pk := pk) at_
      flags ⟨coins.map Coin.output, i, tx⟩)
    (L : HashesLate p lib live I respond H a (10000 * fee + spare) m r old at_.script
      (word sig.length) at_.cap (coins.map Coin.output) below call most method answer)
    (G : Supplies p lib H S V E tx.body depth cost inner e sum fee need)
    (A : ProgramCaller p lib H V E I m r ⟨coins.map Coin.output, i, tx⟩ i wit items space e sum
      inner need deep big)
    (many : ¬Taproots flags pk → 1001 < items.length → ∃ d rate,
      LongSupplies p lib H need d rate items.length ∧
        witnessBudget H fee big + longBudget fee rate items.length ≤ spare)
    (tap : Taproots flags pk → items ≠ [] → ∃ e call most more, TaprootLate p lib H I m (r 27)
      (r 16) ⟨coins.map Coin.output, i, tx⟩ items cost inner fee need big spare e call most more ∧
        TaprootLong p lib H items fee need big spare call more)
    (stack : need + 256 ≤ a.depth) (rich : witnessBudget H fee big + 3 * H.charge 24 ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : sig = input.scriptSig.code.val) (right : pk = coin.output.scriptPubKey.code.val)
    (none' : sig = []) (on : flags.witness = true)
    (found : witnessProgram? pk = some (ver, program))
    (helper : BuildWitness.NativeImage p live m old) (present : r 10 ≠ 0) :
    RunsLate p lib live I respond m r old at_.script (word sig.length) at_.cap
      (scriptCheck flags coins i tx) := by
  obtain ⟨vm, pair, main, alt, u, there⟩ := h.reaches_native none' on found helper present
  refine ⟨_, _, vm, pair, main, alt, u, there, (h.returns_late L there).mono fun t ⟨q, x, J, R⟩ =>
    ⟨x, R.present, R.rested, fun ra => ?_⟩⟩
  have own := List.mem_map_of_mem (f := Coin.output) (List.mem_of_getElem? spent)
  by_cases zero : ver = 0
  · subst zero
    exact h.runs_native G A (many fun ⟨_, _, _, one, _⟩ => by
      rw [found] at one
      exact absurd (congrArg Prod.fst (Option.some.inj one)) (show (0 : Nat) ≠ 1 by decide))
        R.present (R.hashes _ own (right ▸ no_tap found)) stack (by omega) ordered selected spent
      left right none' found on R.rested R.arrival R.wide R.left
  by_cases taproot : ver = 1 ∧ program.length = 32 ∧ flags.taproot = true
  · obtain ⟨rfl, size, active⟩ := taproot
    exact h.taproot_late G A (tap ⟨on, active, program, found, size⟩) stack
      (by unfold witnessBudget at rich; omega) ordered selected spent left right none' found size
      ⟨on, active⟩ R
  · exact h.runs_later G A.verify stack (by unfold laterBudget; unfold witnessBudget at rich; omega)
      ordered selected spent left right none' found
      ⟨zero, fun one size _ => Bool.eq_false_iff.mpr fun yes => taproot ⟨one, size, yes⟩⟩ on
      R.rested R.arrival R.wide R.left

/-- For every witness program inside P2SH, NewEngine computes the hashes, and Execute agrees with
the full Script check. -/
theorem nested_late
    (h : EngineCaller p live I respond rest S V E H a room m r old (pk := pk) at_
      flags ⟨coins.map Coin.output, i, tx⟩)
    (L : HashesLate p lib live I respond H a (10000 * fee + spare) m r old at_.script
      (word sig.length) at_.cap (coins.map Coin.output) below call most method answer)
    (G : Supplies p lib H S V E tx.body depth cost inner e sum fee need)
    (A : ProgramCaller p lib H V E I m r ⟨coins.map Coin.output, i, tx⟩ i wit items space e sum
      inner need deep big)
    (many : 1001 < items.length → ∃ d rate, LongSupplies p lib H need d rate items.length ∧
      witnessBudget H fee big + longBudget fee rate items.length ≤ spare)
    (stack : need + 256 ≤ a.depth) (rich : witnessBudget H fee big + 3 * H.charge 24 ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : sig = input.scriptSig.code.val) (right : pk = coin.output.scriptPubKey.code.val)
    (only : sig = pushEncoding redeem) (lock : isPayToScriptHash pk = true)
    (found : witnessProgram? redeem = some (ver, program)) (on : flags.witness = true)
    (more : PushCode p live m old) (helper : BuildWitness.NativeImage p live m old)
    (answers : PushRuntime p live respond old r m (at_.script + 1) redeem.length) :
    RunsLate p lib live I respond m r old at_.script (word sig.length) at_.cap
      (scriptCheck flags coins i tx) := by
  obtain ⟨vm, pair, main, alt, u, c, there⟩ := h.reaches_nested only lock found on more helper
    answers
  refine ⟨_, _, vm, pair, main, alt, u, there, (h.returns_late L there).mono fun t ⟨q, x, J, R⟩ =>
    ⟨x, R.present, R.rested, fun ra => ?_⟩⟩
  have both := (h.witness on).1
  have own := List.mem_map_of_mem (f := Coin.output) (List.mem_of_getElem? spent)
  by_cases zero : ver = 0
  · subst zero
    exact h.runs_nested G A many R.present (R.hashes _ own (right ▸ hash_no_tap lock)) stack
      (by omega) ordered selected spent left right only lock found both on R.rested R.arrival R.wide
      R.left
  · exact h.runs_later_nested G A.verify stack A.copy (by unfold witnessBudget at rich; omega)
      ordered selected spent left right only lock found ⟨zero, fun _ _ => nofun⟩ both on R.rested
      R.arrival R.wide R.left

end EngineCaller

end BtcLean.Impl.ISA.RV64.NewEngine
