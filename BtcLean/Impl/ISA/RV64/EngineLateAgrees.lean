import BtcLean.Impl.ISA.RV64.EngineHashing
import BtcLean.Impl.ISA.RV64.EngineLateVerdict
import BtcLean.Impl.ISA.RV64.EngineSpendAgrees

/-!
  # A caller with or without cached hashes gets the verdict of Script on RV64

  btcd computes the hashes of a transaction once and passes them for every
  input. For a transaction without witness data, its block validation passes nil
  instead. NewEngine then computes the hashes, but only if the output script or
  the redeem script is a witness program.

  NewEngine first allocates its objects, and the Go runtime answers these calls.
  When it computes the hashes, it also calls the fetcher, hash functions and
  other parts of the runtime. The second library answers these calls. It also
  answers the calls of Execute.

  Checked claims:
  * `EngineCaller.agrees_hashing`: for every spend with scripts that parse and
    that are not both empty, NewEngine and Execute return two nil errors exactly
    if the full Script check accepts the spend. The caller passes the hashes of
    the transaction or nil. This includes Taproot spends. If the caller passes
    nil, then they have one more condition, which every transaction meets that
    is no coinbase transaction: the outpoint of the signed input is not the null
    outpoint.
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
errors. NewEngine starts with the registers `r` and the memory `m`. First `respond` answers its
calls. If the caller passes no cached hashes, then `lib` answers from the place where NewEngine
computes them. -/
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

/-- btcd accepts a spend if and only if the full Script check does. Both scripts are complete, and
they are not both empty. For a witness program, `hashes` says where the engine gets the hashes of
the transaction: from the caller or from NewEngine. The list `more` has the methods of the caller
that NewEngine can call, and `leads` says that the answers that the premises allow are runs. -/
theorem EngineCaller.agrees_hashing
    (h : EngineCaller p live I respond rest S V E H a (10000 * fee + spare) m r old (pk := pk) at_
      flags ⟨coins.map Coin.output, i, tx⟩)
    (T : EngineTools p live protect respond rest m r old at_.script at_.cap sig)
    (G : Supplies p lib H S V E tx.body depth cost inner e sum fee need)
    (A : ProgramCaller p lib H V E I m r ⟨coins.map Coin.output, i, tx⟩ i wit items space e sum
      inner need deep big)
    (many : ¬Taproots flags pk → 1001 < items.length → ∃ d rate,
      LongSupplies p lib H need d rate items.length ∧
        witnessBudget H fee big + longBudget fee rate items.length ≤ spare)
    (hashes : flags.witness = true → ∀ ver, HasProgram sig pk ver →
      Hashing p lib live I respond rest H a (10000 * fee + spare) m r old at_.script
        (word sig.length) at_.cap flags sig pk ⟨coins.map Coin.output, i, tx⟩ items cost inner fee
        need big spare)
    (stack : need + 256 ≤ a.depth) (rich : witnessBudget H fee big + 3 * H.charge 24 ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : sig = input.scriptSig.code.val) (right : pk = coin.output.scriptPubKey.code.val)
    (some' : sig = [] → pk ≠ []) (leads : ∀ s t, rest s t → Leads p respond more s t) :
    AgreesLate p lib respond more r m old (scriptCheck flags coins i tx) := by
  have native (on : flags.witness = true) (none' : sig = []) (ver : Nat) (program : List UInt8)
      (found : witnessProgram? pk = some (ver, program)) :
      AgreesLate p lib respond more r m old (scriptCheck flags coins i tx) := by
    rcases hashes on ver ⟨program, .inl found⟩ with
      ⟨_, _, _, _, _, C, F, tap⟩ | ⟨_, _, _, _, _, L, tap⟩
    · exact ((h.native_runs T G A many C stack rich ordered selected spent left right F tap none' on
        found).agrees leads).late
    · exact (h.native_late L G A many tap stack rich ordered selected spent left right none' on
        found T.native T.present).agrees
  have nested (on : flags.witness = true) (lock : isPayToScriptHash pk = true)
      (plain : witnessProgram? pk = none) (only : sig = pushEncoding (FinalToken.last sig).data)
      (ver : Nat) (program : List UInt8)
      (found : witnessProgram? (FinalToken.last sig).data = some (ver, program)) :
      AgreesLate p lib respond more r m old (scriptCheck flags coins i tx) := by
    have many := many fun ⟨_, _, _, one, _⟩ => nomatch plain.symm.trans one
    rcases hashes on ver ⟨program, .inr ⟨lock, found⟩⟩ with
      ⟨_, _, _, _, _, C, F, -⟩ | ⟨_, _, _, _, _, L, -⟩
    · exact ((h.nested_runs T G A many C stack rich ordered selected spent left right F only lock
        found on).agrees leads).late
    · exact (h.nested_late L G A many stack rich ordered selected spent left right only lock found
        on T.push T.native (T.answers _ _ (FinalToken.nested_shape found).1.2)).agrees
  rcases h.splits T G A stack rich ordered selected spent left right some' native nested with
    ⟨_, out⟩ | out | out | out
  · exact out.agrees.late
  · exact out.agrees.late
  · exact (out.agrees leads).late
  · exact out

end BtcLean.Impl.ISA.RV64.NewEngine
