import BtcLean.Impl.ISA.X86.EngineLateTaproot
import BtcLean.Impl.ISA.X86.EngineProgramGiven
import BtcLean.Impl.ISA.X86.EngineServices

/-!
  # The verdict for a caller without cached hashes on x86-64

  The caller passes nil for the cached hashes and a fetcher for the spent
  outputs. NewEngine finds a witness program and computes the hashes. Then the
  caller calls Execute on the returned engine.

  Checked claims:
  * For every witness program in the output script, Execute agrees with the full
    Script check. This includes every witness of a Taproot output.
  * The same is so for every witness program inside P2SH.
  * Both claims hold with every signature cache that the checks allow.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SigHashes (TapScript)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute (Blocks invoke)
open BtcLean.Impl.ISA.X86.Loop (Fees nestedBudget programCodes)
open BtcLean.Impl.ISA.X86.WitnessTap (TapSupplies)
open BtcLean.Script
open BtcLean.Serialize

/-- NewEngine finds the witness program `g` and computes the hashes for its caller. It returns the
engine `vm` and a nil error. Then the caller calls Execute, which returns the verdict. -/
def JudgedLate (p : Permissions) (lib : Library) (live I : Word → Prop)
    (respond : State → Option State) (m : Memory) (r : Nat → Word) (f : Flags)
    (old fs ra script len cap : Word) (verdict : Bool) : Prop :=
  ∃ hash vm pair main alt s w g, ViaStacks p live respond old fs vm pair main alt r f m s ∧
    Rest p respond s w ∧ w.pc = btcdAMD64NewEngineBase + 2063 ∧ KeepsCaller I fs r m w ∧
    Served p lib (fun t => ∃ x o, x ≠ 0 ∧
      Rested hash I vm pair main alt r x m script len cap t (some g) o ∧
      Served p lib (Judged old ra verdict) (invoke t ra)) w

variable {p : Permissions} {lib : Library} {live I : Word → Prop} {respond : State → Option State}
  {H : GoHeap} {a : StackArea} {m : Memory} {r : Nat → Word} {f : Flags}
  {old fs ra vm pair main alt script len cap wit method : Word} {outs : List TxOut}
  {i count room ver e cost most dear bulk base F need spare c : Nat} {fee : Fees}
  {items : List Item}
  {answer : OutPoint → Option TxOut} {sig pk redeem program : List UInt8} {flags : Script.Flags}
  {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin} {hash verdict : Bool}
  {g : ProgramWords} {body : TxBody} {sc : Word}
  {C : (Word → Prop) → Memory → Word → Prop}

/-- If Execute returns the verdict for every such engine, then the caller sees it. -/
theorem OpensLate.judged
    (o : OpensLate hash p lib live I respond H a room old fs vm pair main alt r f m script len cap g
      outs most body)
    (run : ∀ t q x J, ReturnedLate p H a I J room hash vm pair main alt r m script len cap g outs
      most body q x t → Served p lib (Judged old ra verdict) (invoke t ra)) :
    JudgedLate p lib live I respond m r f old fs ra script len cap verdict := by
  obtain ⟨s, w, path, rest, pc, keeps, served⟩ := o
  exact ⟨hash, vm, pair, main, alt, s, w, g, path, rest, pc, keeps,
    served.mono fun t ⟨q, x, J, R⟩ => ⟨x, _, R.present, R.rested, run t q x J R⟩⟩

/-- The heap for one opcode is enough for the caches of the hash functions. -/
theorem Supplies.cached {ctx : SpendContext}
    (g : Supplies p lib H a fee I m ctx.tx.body base F need) (flags : Script.Flags) (heap : Memory)
    (room : base ≤ H.room heap) : writerAssert.Cached p H heap :=
  (g.price ⟨p, H, ⟨flags, .base, ctx.signatureChecker none none, []⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, fun _ _ => False, fun _ _ _ _ no _ => no, base, need, 0, 0⟩
    rfl rfl (fun _ _ no => no.elim) (Nat.zero_le _) le_rfl le_rfl).cached heap room

/-- A version 0 program is no Taproot output. -/
private theorem no_tap (found : witnessProgram? pk = some (0, program)) : ¬TapScript pk := by
  rintro ⟨key, size, rfl⟩
  simp [witnessProgram?, size] at found

/-- A P2SH output is no Taproot output. -/
private theorem hash_no_tap (lock : isPayToScriptHash pk = true) : ¬TapScript pk := by
  rintro ⟨key, size, rfl⟩
  simp [isPayToScriptHash] at lock

/-- For every witness program in the output script, NewEngine computes the hashes, and Execute
agrees with the full Script check, also with a signature cache whose contract the caller gives. -/
theorem EngineBase.native_lateBy
    {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count ([] : List UInt8).length}
    (h : EngineBase p live I respond a m r f old fs ra (sig := []) (pk := pk) at_ flags
      ⟨coins.map Coin.output, i, tx⟩ sc)
    (L : HashesLate p lib live I respond H a (10000 * F + spare) m r f old fs
      (coins.map Coin.output) e cost most dear bulk method answer)
    (tap : flags.taproot = true → ∀ key, key.length = 32 → pk = Spend.versionOneScript key →
      items ≠ [] →
        TaprootLateWith p lib H a fee I m ⟨coins.map Coin.output, i, tx⟩ items key base F need spare
          sc)
    (g : Supplies p lib H a fee I m tx.body base F need) (more : WitnessSupplies p lib H fee I m)
    (w : WitnessArguments p I m r ⟨coins.map Coin.output, i, tx⟩ wit items room)
    (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ c)
    (long : 1000 < items.length → LongWitness p lib H fee.stack items.length c)
    (rich : nestedBudget H F c ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = []) (right : coin.output.scriptPubKey.code.val = pk)
    (found : witnessProgram? pk = some (ver, program)) (active : flags.witness = true)
    (present : r 0 ≠ 0)
    (held : ∀ K heap, (∀ x, I x → K x ∧ heap x = m x) → C K heap sc)
    (checks : ∀ K heap, C K heap sc → Ecdsa.Needs p lib H fee.stack fee.check K heap →
      SigCache.Checks p lib H (120 + fee.stack) fee.check K heap (C K heap)) :
    JudgedLate p lib live I respond m r f old fs ra at_.script (word ([] : List UInt8).length)
      at_.cap (scriptCheck flags coins i tx) := by
  have fee24 := g.more 24 (by decide)
  have budget : 10000 * F + 4 * H.charge 24 + WitnessStart.startCost H (2 * F) c ≤ spare := by
    unfold nestedBudget at rich
    omega
  obtain ⟨vm, pair, main, alt, o⟩ := h.program_late L (fun heap left => g.cached
    (ctx := ⟨coins.map Coin.output, i, tx⟩) flags heap (by omega)) found active present
  refine o.judged fun t q x J R => ?_
  have own := List.mem_map_of_mem (f := Coin.output) (List.mem_of_getElem? spent)
  by_cases taproot : flags.taproot = true ∧ ver = 1 ∧ program.length = 32
  · obtain ⟨rule, rfl, size⟩ := taproot
    obtain rfl := versionOne_shape found size
    have more' : TapSupplies p lib H a fee I m tx.body base F need := { g with
      between := more.image
      code := more.verify.codes _ (by simp [programCodes]) }
    exact h.taproot_lateBy R ⟨active, rule⟩ size more' w (tap rule program size rfl) (by omega)
      (by unfold WitnessTap.tapBudget; omega) selected spent ordered left right held checks
  by_cases zero : ver = 0
  · subst zero
    exact h.native_runs g more w ⟨R.present, R.hashes _ own (right ▸ no_tap found)⟩ copy long
      budget ordered selected spent left right found active R.rested
      R.arrival R.wide R.left held checks
  exact h.later_runs g more w (by omega) ordered selected spent left right found active zero taproot
    R.rested R.arrival R.wide R.left held checks

/-- For every witness program in the output script, NewEngine computes the hashes, and Execute
agrees with the full Script check. -/
theorem EngineBase.native_late
    {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count ([] : List UInt8).length}
    (h : EngineBase p live I respond a m r f old fs ra (sig := []) (pk := pk) at_ flags
      ⟨coins.map Coin.output, i, tx⟩)
    (L : HashesLate p lib live I respond H a (10000 * F + spare) m r f old fs
      (coins.map Coin.output) e cost most dear bulk method answer)
    (tap : flags.taproot = true → ∀ key, key.length = 32 → pk = Spend.versionOneScript key →
      items ≠ [] →
        TaprootLate p lib H a fee I m ⟨coins.map Coin.output, i, tx⟩ items key base F need spare)
    (g : Supplies p lib H a fee I m tx.body base F need) (more : WitnessSupplies p lib H fee I m)
    (w : WitnessArguments p I m r ⟨coins.map Coin.output, i, tx⟩ wit items room)
    (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ c)
    (long : 1000 < items.length → LongWitness p lib H fee.stack items.length c)
    (rich : nestedBudget H F c ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = []) (right : coin.output.scriptPubKey.code.val = pk)
    (found : witnessProgram? pk = some (ver, program)) (active : flags.witness = true)
    (present : r 0 ≠ 0) :
    JudgedLate p lib live I respond m r f old fs ra at_.script (word ([] : List UInt8).length)
      at_.cap (scriptCheck flags coins i tx) :=
  h.native_lateBy L (fun rule key size eq some => (tap rule key size eq some).nil) g more w copy
    long rich ordered selected spent left right found active present (C := fun _ _ x => x = 0)
    (fun _ _ _ => rfl) fun K heap _ => (g.runtime.signing K heap).checks

/-- For every witness program inside P2SH, NewEngine computes the hashes, and Execute agrees with
the full Script check, also with a signature cache whose contract the caller gives. -/
theorem EngineBase.wrapped_lateBy
    {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count sig.length}
    (h : EngineBase p live I respond a m r f old fs ra (pk := pk) at_ flags
      ⟨coins.map Coin.output, i, tx⟩ sc)
    (L : HashesLate p lib live I respond H a (10000 * F + spare) m r f old fs
      (coins.map Coin.output) e cost most dear bulk method answer)
    (g : Supplies p lib H a fee I m tx.body base F need) (more : WitnessSupplies p lib H fee I m)
    (services : SpendServices p live respond m r f old fs pk)
    (w : WitnessArguments p I m r ⟨coins.map Coin.output, i, tx⟩ wit items room)
    (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ c)
    (long : 1000 < items.length → LongWitness p lib H fee.stack items.length c)
    (rich : nestedBudget H F c ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = sig) (right : coin.output.scriptPubKey.code.val = pk)
    (only : sig = pushEncoding redeem) (lock : isPayToScriptHash pk = true)
    (found : witnessProgram? redeem = some (ver, program)) (active : flags.witness = true)
    (held : ∀ K heap, (∀ x, I x → K x ∧ heap x = m x) → C K heap sc)
    (checks : ∀ K heap, C K heap sc → Ecdsa.Needs p lib H fee.stack fee.check K heap →
      SigCache.Checks p lib H (120 + fee.stack) fee.check K heap (C K heap)) :
    JudgedLate p lib live I respond m r f old fs ra at_.script (word sig.length) at_.cap
      (scriptCheck flags coins i tx) := by
  have fee24 := g.more 24 (by decide)
  obtain ⟨vm, pair, main, alt, cap, o⟩ := h.nested_late L (fun heap left => g.cached
    (ctx := ⟨coins.map Coin.output, i, tx⟩) flags heap (by omega)) only lock found
    (.inr services.blocks) active services.deep services.code
    (services.answers _ _ ((nested_shape found).1.2.trans (by decide)))
  refine o.judged fun t q x J R => ?_
  have own := List.mem_map_of_mem (f := Coin.output) (List.mem_of_getElem? spent)
  by_cases zero : ver = 0
  · subst zero
    exact h.nested_runs g more w ⟨R.present, R.hashes _ own (right ▸ hash_no_tap lock)⟩ copy long
      rich ordered selected spent left right only lock found active R.rested
      R.arrival R.wide R.left held checks
  exact h.later_nested_runs g more w copy rich ordered selected spent left right only lock found
    active zero R.rested R.arrival R.wide R.left held checks

/-- For every witness program inside P2SH, NewEngine computes the hashes, and Execute agrees with
the full Script check. -/
theorem EngineBase.wrapped_late
    {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count sig.length}
    (h : EngineBase p live I respond a m r f old fs ra (pk := pk) at_ flags
      ⟨coins.map Coin.output, i, tx⟩)
    (L : HashesLate p lib live I respond H a (10000 * F + spare) m r f old fs
      (coins.map Coin.output) e cost most dear bulk method answer)
    (g : Supplies p lib H a fee I m tx.body base F need) (more : WitnessSupplies p lib H fee I m)
    (services : SpendServices p live respond m r f old fs pk)
    (w : WitnessArguments p I m r ⟨coins.map Coin.output, i, tx⟩ wit items room)
    (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ c)
    (long : 1000 < items.length → LongWitness p lib H fee.stack items.length c)
    (rich : nestedBudget H F c ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = sig) (right : coin.output.scriptPubKey.code.val = pk)
    (only : sig = pushEncoding redeem) (lock : isPayToScriptHash pk = true)
    (found : witnessProgram? redeem = some (ver, program)) (active : flags.witness = true) :
    JudgedLate p lib live I respond m r f old fs ra at_.script (word sig.length) at_.cap
      (scriptCheck flags coins i tx) :=
  h.wrapped_lateBy L g more services w copy long rich ordered selected spent left right only lock
    found active (C := fun _ _ x => x = 0) (fun _ _ _ => rfl)
    fun K heap _ => (g.runtime.signing K heap).checks

end BtcLean.Impl.ISA.X86.NewEngine
