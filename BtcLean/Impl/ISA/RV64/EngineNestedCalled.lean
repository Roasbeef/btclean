import BtcLean.Impl.ISA.RV64.EngineLater
import BtcLean.Impl.ISA.RV64.EngineNested
import BtcLean.Impl.ISA.RV64.LoopLaterNested

/-!
# btcd on RV64 runs a spend of a witness program inside P2SH

The output script is a P2SH script, and the P2SH and witness rules are active. The input
script is the shortest push of a witness program, as the witness rule demands.

Checked claims:

* `EngineCaller.returns_nested`: `NewEngine` returns an engine that holds the P2SH mark,
  the version and the program.
* `EngineCaller.judges_later_nested`: for a version other than zero, `Execute` then returns
  nil if and only if the Script rule accepts the spend. The witness is arbitrary.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.FinalToken (last nested_shape)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute (invoke)
open BtcLean.Impl.ISA.RV64.Loop
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script
open BtcLean.Serialize

variable {p : Permissions} {live I : Word → Prop} {respond : State → Option State}
  {rest : State → State → Prop} {S V E : Service} {H : GoHeap} {a : StackArea}
  {room i n count need fee spare depth cost inner e sum big : Nat} {m : Memory} {r : Nat → Word}
  {old ra vm pair main alt c : Word} {sig pk redeem program : List UInt8} {lib : Library}
  {flags : Script.Flags} {ctx : SpendContext} {s : State} {coins : List Coin} {tx : Tx}
  {input : TxIn} {coin : Coin}
  {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count sig.length}

namespace EngineCaller

/-- `NewEngine` returns an engine that holds the witness program of the redeem script. The
caller must give the cached hashes, and it gives no list of the spent outputs. -/
theorem returns_nested
    (h : EngineCaller p live I respond rest S V E H a room m r old (pk := pk) at_ flags ctx)
    (only : sig = pushEncoding redeem) (lock : isPayToScriptHash pk = true)
    (found : witnessProgram? redeem = some (n, program)) (on : flags.witness = true)
    (more : PushCode p live m old) (helper : BuildWitness.NativeImage p live m old)
    (fetch : Loaded live old m btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut
      (TextAccess p btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut.size))
    (cache : r 17 ≠ 0) (fetcher : r 9 = 0)
    (answers : PushRuntime p live respond old r m (at_.script + 1) redeem.length)
    (weaker : ∀ s t, PushAnswers p respond old r (at_.script + 1) redeem.length s t → rest s t) :
    ∃ vm pair main alt s c, (program.length ≤ c.toNat ∧ c.toNat < 2 ^ 63) ∧
      Built true (words (word n) (at_.script + 3) (word program.length) c) rest p live respond old
        vm pair main alt r m at_.script (word sig.length) at_.cap s := by
  obtain ⟨clean, push, minimal, active, p2sh⟩ := h.bits
  obtain ⟨both, observed, -⟩ := h.witness on
  obtain ⟨deep, take⟩ := h.wrapped on lock
  obtain ⟨-, shape, -, pushes, final⟩ := nested_shape found
  rw [← only] at final pushes
  obtain ⟨vm, pair, main, alt, s, c, fits, ret⟩ :=
    NewEngine.returns_nested h.setup at_ observed clean push minimal
      (fun none => absurd ((active.mp none).symm.trans on) (by decide))
      (fun none => absurd ((p2sh.mp none).symm.trans both) (by decide)) h.top h.objects h.engine
      h.array h.free deep h.parser h.scanner h.unlocking h.locking h.size lock h.short.1 pushes
      (scriptHash_plain lock) (final.symm ▸ found) (by rw [final]; exact only.trans shape)
      h.stack h.allocations helper take more fetch cache fetcher (final.symm ▸ answers) h.source
      h.link
  obtain ⟨mid, before, model, via, run, ret⟩ := ret
  rw [final] at run
  exact ⟨vm, pair, main, alt, s, c, fits, mid, before, model, via, weaker _ _ run, ret⟩

/-- The engine and the memory hold the program and the witness of the input. -/
theorem nested_input
    (h : EngineCaller p live I respond rest S V E H a room m r old (pk := pk) at_ flags ctx)
    (only : sig = pushEncoding redeem) (found : witnessProgram? redeem = some (n, program))
    (later : n ≠ 0)
    (ret : Built true (words (word n) (at_.script + 3) (word program.length) c) rest p live
      respond old vm pair main alt r m at_.script (word sig.length) at_.cap s)
    (arrival : Arrival p H a (r 27) I vm pair main alt s.mem) :
    ∃ wit some' space, LaterInput p vm i (at_.script + 3) program n wit some' space
      (taken vm pair I) s.mem := by
  obtain ⟨wit, some', space, held⟩ := h.input_slice ret arrival
  obtain ⟨inner, -, many, -⟩ := later_shape found later
  have length := congrArg List.length (only.trans (nested_shape found).2.1)
  have size : redeem.length = program.length + 2 := by rw [inner]; rfl
  rw [List.length_cons, size] at length
  have low := (h.unlocking.access.lookup 0 (by omega)).2.2.1.1
  have three : (at_.script + 3).toNat = at_.script.toNat + 3 := by
    rw [BitVec.toNat_add]
    change (at_.script.toNat + 3) % 2 ^ 64 = _
    omega
  refine ⟨wit, some', space, held,
    ⟨ret.fields.program 1, ret.fields.program 2, ret.fields.program 0⟩, fun nil => ?_, ?_⟩
  · rw [nil] at three
    exact absurd three (by change (0 : Nat) ≠ _; omega)
  · refine ⟨by omega, fun k lt => ?_⟩
    have := (h.unlocking.access.lookup (3 + k) (by omega)).2.2.1.2 (3 + k) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at this
    exact this

/-- The loop starts at the input script, which has one push and no signature opcode. -/
theorem nested_bare (only : sig = pushEncoding redeem)
    (found : witnessProgram? redeem = some (n, program)) :
    ∀ t ∈ Token.readAll sig, Bare t.opcode := by
  obtain ⟨few, -, tokens, -⟩ := nested_shape found
  rw [only, tokens]
  rintro t (_ | ⟨_, ⟨⟩⟩)
  refine .inl ?_
  change (UInt8.ofNat redeem.length).toNat ≤ 96
  rw [UInt8.toNat_ofNat_of_lt' (by unfold UInt8.size; omega)]
  omega

/-- `Execute` agrees with the full Script check on every engine with a witness program of a
later version inside P2SH. -/
theorem judges_later_nested
    (h : EngineCaller p live I respond rest S V E H a (10000 * fee + spare) m r old (pk := pk) at_
      flags ⟨coins.map Coin.output, i, tx⟩)
    (G : Supplies p lib H S V E tx.body depth cost inner e sum fee need)
    (verify : Linked p I m (btcdRV64VerifyWitnessProgramBase, btcdRV64VerifyWitnessProgram))
    (deep : need + 256 ≤ a.depth) (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ big)
    (rich : 10521 * fee + H.charge 96 + 16 * H.charge 24 + big ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : sig = input.scriptSig.code.val) (right : pk = coin.output.scriptPubKey.code.val)
    (only : sig = pushEncoding redeem) (lock : isPayToScriptHash pk = true)
    (found : witnessProgram? redeem = some (n, program)) (U : Unstarted flags n program true)
    (p2sh : flags.p2sh = true) (active : flags.witness = true)
    (ret : Built true (words (word n) (at_.script + 3) (word program.length) c) rest p live
      respond old vm pair main alt r m at_.script (word sig.length) at_.cap s) :
    Served p lib (Judged r old ra (scriptCheck flags coins i tx)) (invoke s ra) := by
  obtain ⟨arrival, enough⟩ := h.later _ _ _ _ _ _ _ ret
  obtain ⟨wit, some', space, input⟩ := h.nested_input only found U.1 ret arrival
  have code : ∀ J heap, (∀ x, taken vm pair I x → J x ∧ heap x = s.mem x) →
      Linked p J heap (btcdRV64VerifyWitnessProgramBase, btcdRV64VerifyWitnessProgram) :=
    fun J heap same => ⟨verify.1, verify.2.1.mono fun x mem => (same x (.inl mem)).1,
      fun k lt => ((same _ (.inl (verify.2.1.2 k lt))).2.trans
        (h.same ret _ (verify.2.1.2 k lt))).trans (verify.2.2 k lt)⟩
  have filled : sig ≠ [] := by
    rw [only, (nested_shape found).2.1]
    exact List.cons_ne_nil _ _
  exact ((h.needs G ret arrival).later_nested_accepts code
    ⟨h.called (k := 0) ret arrival (ite_eq_right filled).symm deep
        (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right fee (h.given_good _).1) spare) enough)
        (.inr (nested_bare only found)), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, input,
      (congrArg (readLE s.mem · 8) (BitVec.add_assoc vm 128 16)).symm.trans
        ret.fields.list.1.2.2,
      ⟨arrival.list.read.1, fun k lt => ⟨arrival.list.read.2 k lt, .inr (.inl
        (hits_offset (a := pair) (n := 48) lt))⟩⟩, h.area.2, copy, by
        have := Nat.mul_le_mul_right fee h.short.2
        change pk.length * fee + (520 * fee + (3 * H.charge 24 + H.charge 24 + 2 * H.charge 24) +
          (H.charge 24 + (H.charge 24 + H.charge 24) + fee + H.charge 96 + H.charge 24)) +
            H.charge 24 + big ≤ spare
        omega⟩
    ordered selected spent left right only lock found U p2sh active).mono
      fun _ done => h.judged ⟨rfl, rfl⟩ done

end EngineCaller

end BtcLean.Impl.ISA.RV64.NewEngine
