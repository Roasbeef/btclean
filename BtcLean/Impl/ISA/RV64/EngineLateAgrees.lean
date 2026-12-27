import BtcLean.Impl.ISA.RV64.EngineLateVerdict
import BtcLean.Impl.ISA.RV64.EngineSpendAgrees

/-!
  # A caller without cached hashes gets the verdict of Script on RV64

  btcd's block validation passes nil for the cached hashes of a transaction
  without witness data. Such a caller also gives NewEngine a fetcher for the
  spent outputs. NewEngine computes the hashes only if the output script or the
  redeem script is a witness program.

  NewEngine first allocates its objects, and the Go runtime answers these calls.
  When it computes the hashes, it also calls the fetcher, hash functions and
  other parts of the runtime. The second library answers these calls. It also
  answers the calls of Execute.

  Checked claims:
  * For every spend of such a caller with scripts that parse and that are not
    both empty, NewEngine and Execute return two nil errors exactly if the full
    Script check accepts the spend.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute (invoke)
open BtcLean.Impl.ISA.RV64.Loop
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script
open BtcLean.Serialize

/-- NewEngine and Execute give `verdict` to a caller that accepts a spend exactly if both return nil
errors. The caller passes no cached hashes. NewEngine starts with the registers `r` and the memory
`m`. First `respond` answers its calls. From the place where it computes the hashes, `lib` does. -/
def AgreesLate (p : Permissions) (lib : Library) (respond : State → Option State)
    (more : List Word) (r : Nat → Word) (m : Memory) (old : Word) (verdict : Bool) : Prop :=
  Served p (answers respond more) (fun w => Failed r w ∧ verdict = false ∨
    Served p lib (fun t => Opened r t ∧ ∀ ra, Served p lib (Judged r old ra verdict) (invoke t ra))
      w) ⟨btcdRV64NewEngineBase, r, m⟩

variable {p : Permissions} {live protect I : Word → Prop} {respond : State → Option State}
  {rest : State → State → Prop} {S V E : Service} {H : GoHeap} {a : StackArea}
  {space i need fee spare depth cost inner e sum deep big below call most : Nat}
  {m : Memory} {r : Nat → Word} {old wit method data len cap : Word} {sig pk : List UInt8}
  {lib : Library} {flags : Script.Flags} {items : List Item} {coins : List Coin} {tx : Tx}
  {input : TxIn} {coin : Coin} {more : List Word} {answer : OutPoint → Option TxOut}
  {verdict : Bool}
  {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i tx.body.inputs.val.length
    sig.length}

/-- A spend for which NewEngine needs no hashes. -/
theorem Agrees.late (h : Agrees p lib respond more r m old verdict) :
    AgreesLate p lib respond more r m old verdict :=
  Served.mono h fun _ done => done.imp_right .done

/-- A spend for which NewEngine computes the hashes. -/
theorem RunsLate.agrees (h : RunsLate p lib live I respond m r old data len cap verdict) :
    AgreesLate p lib respond more r m old verdict := by
  obtain ⟨_, _, vm, pair, main, alt, w, found, runs⟩ := h
  obtain ⟨_, _, via, rest, ⟨-, -, -, -, -, -, data⟩, -⟩ := found
  refine ((Leads.of_stacks via).trans (Leads.of_rest rest)) _ (.done (.inr (runs.mono ?_)))
  rintro t ⟨x, -, R, runs⟩
  exact ⟨⟨R.back.1, R.back.2.1, R.back.2.2, R.self ▸ data.engine.1.1, R.success⟩, runs⟩

/-- btcd accepts a spend of a caller without cached hashes if and only if the full Script check
does. The caller gives a fetcher that finds all spent outputs. Both scripts are complete, and they
are not both empty. btcd passes no hashes only for a transaction without witness data, so a Taproot
output has an empty witness here. -/
theorem EngineCaller.agrees_late
    (h : EngineCaller p live I respond rest S V E H a (10000 * fee + spare) m r old (pk := pk) at_
      flags ⟨coins.map Coin.output, i, tx⟩)
    (L : HashesLate p lib live I respond H a (10000 * fee + spare) m r old at_.script
      (word sig.length) at_.cap (coins.map Coin.output) below call most method answer)
    (T : EngineTools p live protect respond rest m r old at_.script at_.cap sig)
    (G : Supplies p lib H S V E tx.body depth cost inner e sum fee need)
    (A : ProgramCaller p lib H V E I m r ⟨coins.map Coin.output, i, tx⟩ i wit items space e sum
      inner need deep big)
    (many : 1001 < items.length → ∃ d rate, LongSupplies p lib H need d rate items.length ∧
      witnessBudget H fee big + longBudget fee rate items.length ≤ spare)
    (empty : Taproots flags pk → items = [])
    (stack : need + 256 ≤ a.depth) (rich : witnessBudget H fee big + 3 * H.charge 24 ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : sig = input.scriptSig.code.val) (right : pk = coin.output.scriptPubKey.code.val)
    (some' : sig = [] → pk ≠ []) (leads : ∀ s t, rest s t → Leads p respond more s t) :
    AgreesLate p lib respond more r m old (scriptCheck flags coins i tx) := by
  have calm : ∀ s, rest s s := fun s => T.weaker s s (.inl rfl)
  have full : sig ≠ [] ∨ pk ≠ [] := by
    by_cases nil : sig = []
    · exact .inr (some' nil)
    · exact .inl nil
  -- A P2SH input that is not push-only.
  by_cases bad : (flags.p2sh && isPayToScriptHash pk) = true ∧ isPushOnly sig = false
  · obtain ⟨on, lock⟩ := Bool.and_eq_true_iff.mp bad.1
    exact (h.refuses T.error T.responses ordered selected spent left.symm right.symm bad.2 lock
      on).agrees.late
  have push : (flags.p2sh && isPayToScriptHash pk) = true → isPushOnly sig = true := fun both =>
    by_contra fun no => bad ⟨both, Bool.eq_false_iff.mpr no⟩
  -- No witness program runs.
  have base (plain : flags.witness = true → witnessProgram? pk = none ∧ tx.inputWitness i = [] ∧
      (isPayToScriptHash pk = true → witnessProgram? (FinalToken.last sig).data = none)) :
      AgreesLate p lib respond more r m old (scriptCheck flags coins i tx) := by
    obtain ⟨vm, pair, main, alt, s, ret⟩ := h.returns calm full push plain
    refine (Runs.agrees ⟨_, _, vm, pair, main, alt, s, ret, fun _ => h.judges G stack A.copy
      (by unfold witnessBudget at rich; omega) ordered selected spent left right some' push ?_ ret⟩
      leads).late
    cases on : flags.witness with
    | false => exact .inl rfl
    | true =>
      obtain ⟨none', bare, absent⟩ := plain on
      exact .inr ⟨bare, none', fun lock redeem tail ok =>
        (redeem_program h.short.1 (push (by rw [(h.witness on).1, lock]; rfl)) ok).trans
          (absent lock)⟩
  cases on : flags.witness with
  | false => exact base fun yes => absurd (on.symm.trans yes) (by decide)
  | true =>
  have hash (lock : isPayToScriptHash pk = true) : isPushOnly sig = true := push (by
    rw [(h.witness on).1, lock]
    rfl)
  -- A spend that the witness rule refuses.
  cases reason : refusal sig pk (tx.inputWitness i) with
  | some k =>
    refine (h.refuses_witness reason on full hash T.refusal T.box (fun wrapped =>
      ⟨T.native, T.push, fun j _ _ => T.answers _ _ ?_⟩) ordered selected spent left
        right).agrees.late
    subst wrapped
    unfold refusal at reason
    split at reason
    · split at reason <;> cases reason
    split at reason
    · next both =>
      obtain ⟨⟨ver, program⟩, found⟩ := Option.isSome_iff_exists.mp both.2
      exact (FinalToken.nested_shape found).1.2
    · split at reason <;> cases reason
  | none =>
  unfold refusal at reason
  split at reason
  · next found =>
    -- A native witness program.
    obtain ⟨⟨ver, program⟩, found⟩ := Option.isSome_iff_exists.mp found
    split at reason
    · next none' =>
      exact (h.native_late L G A many empty stack rich ordered selected spent left right none' on
        found T.native T.present).agrees
    · cases reason
  next plain =>
  rw [Option.not_isSome_iff_eq_none] at plain
  split at reason
  · next both =>
    -- A witness program inside P2SH.
    obtain ⟨lock, found⟩ := both
    obtain ⟨⟨ver, program⟩, found⟩ := Option.isSome_iff_exists.mp found
    split at reason
    · next only =>
      exact (h.nested_late L G A many stack rich ordered selected spent left right only lock found
        on T.push T.native (T.answers _ _ (FinalToken.nested_shape found).1.2)).agrees
    · cases reason
  next none' =>
  split at reason
  · next bare =>
    exact base fun _ => ⟨plain, bare, fun lock =>
      Option.not_isSome_iff_eq_none.mp fun found => none' ⟨lock, found⟩⟩
  · cases reason

end BtcLean.Impl.ISA.RV64.NewEngine
