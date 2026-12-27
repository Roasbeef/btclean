import BtcLean.Impl.ISA.RV64.EngineHashCaller
import BtcLean.Impl.ISA.RV64.EngineLater
import BtcLean.Impl.ISA.RV64.EngineNestedCalled
import BtcLean.Impl.ISA.RV64.EngineProgramCalled
import BtcLean.Impl.ISA.RV64.EngineReaches
import BtcLean.Impl.ISA.RV64.EngineRefusesPush
import BtcLean.Impl.ISA.RV64.EngineRefusesSpends
import BtcLean.Impl.ISA.RV64.EngineTaprootCalled

/-!
  # The verdict for a witness program with cached hashes on RV64

  The caller passes the hashes of the transaction. It can also give a source of the spent outputs.
  For Taproot spends it must do so, because their signature hash covers all spent outputs.

  Checked claims:
  * `EngineCaller.native_runs`: for every witness program in the output script, NewEngine returns
    an engine, and Execute agrees with the full Script check.
  * `EngineCaller.nested_runs`: the same is so for every witness program inside P2SH.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute (invoke)
open BtcLean.Impl.ISA.RV64.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script
open BtcLean.Serialize

/-- What NewEngine needs apart from the premises about its caller: the code and the runtime
calls for the errors and for a witness program inside P2SH. -/
structure EngineTools (p : Permissions) (live protect : Word → Prop)
    (respond : State → Option State) (rest : State → State → Prop) (m : Memory) (r : Nat → Word)
    (old script cap : Word) (sig : List UInt8) : Prop where
  /-- The functions that find a witness program. -/
  native : BuildWitness.NativeImage p live m old
  /-- The functions for the errors of the witness rule. -/
  refusal : BuildWitness.Image p live m old
  /-- The functions that build and compare the push of a redeem script. -/
  push : PushCode p live m old
  /-- The function that looks for the spent output. -/
  fetch : Loaded live old m btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut
    (TextAccess p btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut.size)
  /-- The output script does not start at the address zero. -/
  present : r 10 ≠ 0
  /-- The runtime answers the requests for the push of a redeem script. -/
  answers : ∀ src n, n ≤ 42 → PushRuntime p live respond old r m src n
  /-- The premises about the caller allow no answer or these answers. -/
  weaker : ∀ s t, Rest p respond old r s t → rest s t
  /-- The runtime copies the errors of the witness rule. -/
  box : RefusalRuntime p live respond old r m
  /-- The code and the data for the errors of the push-only test. -/
  error : PushErrorImage p live protect m old script sig.length
  /-- The runtime answers the calls for these errors. -/
  responses : PushResponses p live protect respond old m r script cap sig

/-- The caller gives no source of spent outputs, or a source that answers with the output at
`out`. Its answers satisfy the premises about the caller. -/
def Supplied (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (rest : State → State → Prop) (old : Word) (m : Memory) (r : Nat → Word)
    (n rows row method out : Word) : Prop :=
  r 9 = 0 ∨ Source p live respond old m r n rows row method out ∧
    ∀ s t, Sourced p live respond old m r n row method out s t → rest s t

/-- The spend has a native Taproot output, and the rule for it is active. -/
def Taproots (flags : Script.Flags) (pk : List UInt8) : Prop :=
  flags.witness = true ∧ flags.taproot = true ∧
    ∃ key, witnessProgram? pk = some (1, key) ∧ key.length = 32

variable {p : Permissions} {live protect I : Word → Prop} {respond : State → Option State}
  {rest : State → State → Prop} {S V E : Service} {H : GoHeap} {a : StackArea}
  {space i need fee spare depth cost inner e sum deep big ver : Nat}
  {m : Memory}
  {r : Nat → Word}
  {old wit n rows row method out : Word} {sig pk program : List UInt8}
  {lib : Library}
  {flags : Script.Flags}
  {items : List Item} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i tx.body.inputs.val.length
    sig.length}

/-- NewEngine returns an engine and a nil error. After that Execute returns a nil error
exactly if `verdict` holds, for every return address. -/
def Runs (p : Permissions) (lib : Library) (live : Word → Prop) (respond : State → Option State)
    (rest : State → State → Prop) (m : Memory) (r : Nat → Word) (old script len cap : Word)
    (verdict : Bool) : Prop :=
  ∃ hash g vm pair main alt s,
    Built hash g rest p live respond old vm pair main alt r m script len cap s ∧
      ∀ ra, Served p lib (Judged r old ra verdict) (invoke s ra)

/-- NewEngine returns the engine from the place where it looks for the spent output. With a
source the engine has the table of spent outputs. -/
theorem Reached.ends {hash : Bool} {g : Fin 4 → Word} {vm pair main alt script len cap : Word}
    {s : State} (h : Reached hash g p live respond old vm pair main alt r m script len cap s)
    (E : Ending p live respond old m r)
    (F : Supplied p live respond rest old m r n rows row method out)
    (weaker : ∀ s t, Rest p respond old r s t → rest s t) :
    ∃ t, Built hash g rest p live respond old vm pair main alt r m script len cap t ∧
      (r 9 ≠ 0 → ∃ q, Built hash g (SourcedAt p live respond old m r n row method out q) p live
        respond old vm pair main alt r m script len cap t ∧
          Tabled p live old r n out vm q t.mem) := by
  rcases F with none' | ⟨F, more⟩
  · obtain ⟨t, ret⟩ := h.returns E none' weaker
    exact ⟨t, ret, fun some' => absurd none' some'⟩
  · obtain ⟨q, t, own, ret, tab⟩ := h.fetches E F more
    exact ⟨t, ret, fun _ => ⟨q, own, tab⟩⟩

namespace EngineCaller

/-- For every witness program in the output script, NewEngine returns an engine, and Execute agrees
with the full Script check. -/
theorem native_runs
    (h : EngineCaller p live I respond rest S V E H a (10000 * fee + spare) m r old (pk := pk) at_
      flags ⟨coins.map Coin.output, i, tx⟩)
    (T : EngineTools p live protect respond rest m r old at_.script at_.cap sig)
    (G : Supplies p lib H S V E tx.body depth cost inner e sum fee need)
    (A : ProgramCaller p lib H V E I m r ⟨coins.map Coin.output, i, tx⟩ i wit items space e sum
      inner need deep big)
    (many : ¬Taproots flags pk → 1001 < items.length → ∃ d rate,
      LongSupplies p lib H need d rate items.length ∧
        witnessBudget H fee big + longBudget fee rate items.length ≤ spare)
    (C : HashCaller p I m r flags sig pk tx.body)
    (stack : need + 256 ≤ a.depth) (rich : witnessBudget H fee big + 3 * H.charge 24 ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : sig = input.scriptSig.code.val) (right : pk = coin.output.scriptPubKey.code.val)
    (F : Supplied p live respond rest old m r n rows row method out)
    (tap : Taproots flags pk → r 9 ≠ 0 ∧ ∃ e call most more, TaprootCaller p lib live I respond H a
      (10000 * fee + spare) m r old at_.script (word sig.length) at_.cap n row method out
      ⟨coins.map Coin.output, i, tx⟩ items cost inner fee need big spare e call most more ∧
        TaprootLong p lib H items fee need big spare call more)
    (none' : sig = []) (on : flags.witness = true)
    (found : witnessProgram? pk = some (ver, program)) :
    Runs p lib live respond rest m r old at_.script (word sig.length) at_.cap
      (scriptCheck flags coins i tx) := by
  obtain ⟨vm, pair, main, alt, u, there⟩ := h.reaches_native none' on found T.native T.present
  have present := C.present on ver ⟨_, .inl found⟩
  obtain ⟨s, ret, table⟩ := there.ends (h.ending T.fetch present) F T.weaker
  refine ⟨_, _, vm, pair, main, alt, s, ret, ?_⟩
  by_cases zero : ver = 0
  · subst zero
    exact fun _ => h.judges_native G A (many fun ⟨_, _, _, one, _⟩ => by
      rw [found] at one
      exact absurd (congrArg Prod.fst (Option.some.inj one)) (show (0 : Nat) ≠ 1 by decide))
        present (C.hashes on ⟨_, .inl found⟩) stack (by omega) ordered selected spent left right
      none' found on ret
  by_cases taproot : ver = 1 ∧ program.length = 32 ∧ flags.taproot = true
  · -- A Taproot output.
    obtain ⟨rfl, size, active⟩ := taproot
    obtain ⟨some', _, _, _, _, K, long⟩ := tap ⟨on, active, program, found, size⟩
    obtain ⟨q, own, tab⟩ := table some'
    have inside : (r 14).toNat < n.toNat := F.elim (fun no => absurd no some') fun F =>
      F.1.look.inside
    exact fun _ => h.judges_taproot G A K long stack inside ordered selected spent left right none'
      found size ⟨on, active⟩ ret own tab
  · exact fun _ => h.judges_later G A.verify stack (by
      unfold laterBudget; unfold witnessBudget at rich; omega) ordered selected spent left right
      none' found ⟨zero, fun one size _ => Bool.eq_false_iff.mpr fun yes =>
        taproot ⟨one, size, yes⟩⟩ on ret

/-- For every witness program inside P2SH, NewEngine returns an engine, and Execute agrees with the
full Script check. -/
theorem nested_runs
    (h : EngineCaller p live I respond rest S V E H a (10000 * fee + spare) m r old (pk := pk) at_
      flags ⟨coins.map Coin.output, i, tx⟩)
    (T : EngineTools p live protect respond rest m r old at_.script at_.cap sig)
    (G : Supplies p lib H S V E tx.body depth cost inner e sum fee need)
    (A : ProgramCaller p lib H V E I m r ⟨coins.map Coin.output, i, tx⟩ i wit items space e sum
      inner need deep big)
    (many : 1001 < items.length → ∃ d rate, LongSupplies p lib H need d rate items.length ∧
      witnessBudget H fee big + longBudget fee rate items.length ≤ spare)
    (C : HashCaller p I m r flags sig pk tx.body)
    (stack : need + 256 ≤ a.depth) (rich : witnessBudget H fee big + 3 * H.charge 24 ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : sig = input.scriptSig.code.val) (right : pk = coin.output.scriptPubKey.code.val)
    (F : Supplied p live respond rest old m r n rows row method out)
    (only : sig = pushEncoding (FinalToken.last sig).data) (lock : isPayToScriptHash pk = true)
    (found : witnessProgram? (FinalToken.last sig).data = some (ver, program))
    (on : flags.witness = true) :
    Runs p lib live respond rest m r old at_.script (word sig.length) at_.cap
      (scriptCheck flags coins i tx) := by
  have both := (h.witness on).1
  obtain ⟨vm, pair, main, alt, u, c, there⟩ := h.reaches_nested only lock found on T.push
    T.native (T.answers _ _ (FinalToken.nested_shape found).1.2)
  have present := C.present on ver ⟨_, .inr ⟨lock, found⟩⟩
  obtain ⟨s, ret, -⟩ := there.ends (h.ending T.fetch present) F T.weaker
  refine ⟨_, _, vm, pair, main, alt, s, ret, ?_⟩
  by_cases zero : ver = 0
  · subst zero
    exact fun _ => h.judges_nested G A many present (C.hashes on ⟨_, .inr ⟨lock, found⟩⟩) stack
      (by omega) ordered selected spent left right only lock found both on ret
  · exact fun _ => h.judges_later_nested G A.verify stack A.copy (by
      unfold witnessBudget at rich; omega) ordered selected spent left right only lock found
      ⟨zero, fun _ _ => nofun⟩ both on ret

end EngineCaller

end BtcLean.Impl.ISA.RV64.NewEngine
