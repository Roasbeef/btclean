import BtcLean.Impl.ISA.RV64.EngineLater
import BtcLean.Impl.ISA.RV64.EngineNested
import BtcLean.Impl.ISA.RV64.LoopLaterNested

/-!
# btcd on RV64 runs a spend of a witness program inside P2SH

The output script is a P2SH script, and the P2SH and witness rules are active. The input
script is the shortest push of a witness program, as the witness rule demands.

Checked claims:

* `EngineCaller.judges_later_nested`: for a version other than zero, `Execute` returns
  nil if and only if the Script rule accepts the spend. The witness is arbitrary.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.FinalToken (nested_shape)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute (invoke)
open BtcLean.Impl.ISA.RV64.Loop
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script
open BtcLean.Serialize

variable {p : Permissions} {live I K : Word → Prop} {respond : State → Option State}
  {rest : State → State → Prop} {S V E : Service} {H : GoHeap} {a : StackArea}
  {room i n count need fee spare depth cost inner e sum big : Nat} {m : Memory} {r : Nat → Word}
  {old ra vm pair main alt c x : Word} {sig pk redeem program : List UInt8} {lib : Library}
  {flags : Script.Flags} {ctx : SpendContext} {s : State} {coins : List Coin} {tx : Tx}
  {input : TxIn} {coin : Coin}
  {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count sig.length}

namespace EngineCaller

/-- The engine and the memory hold the program and the witness of the input. -/
theorem nested_input
    (h : EngineCaller p live I respond rest S V E H a room m r old (pk := pk) at_ flags ctx)
    (only : sig = pushEncoding redeem) (found : witnessProgram? redeem = some (n, program))
    (later : n ≠ 0)
    (ret : Rested true (words (word n) (at_.script + 3) (word program.length) c) I vm pair
      main alt r x m at_.script (word sig.length) at_.cap s)
    (arrival : Arrival p H a (r 27) K vm pair main alt s.mem) (wide : ∀ y, I y → K y) :
    ∃ wit some' space, LaterInput p vm i (at_.script + 3) program n wit some' space
      (taken vm pair K) s.mem := by
  obtain ⟨wit, some', space, held⟩ := h.input_slice ret arrival wide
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
    have mine := h.scripts.1.2 (3 + k) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at this mine
    exact ⟨this, .inl (wide _ mine)⟩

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
later version inside P2SH. The engine can point to any hashes. -/
theorem runs_later_nested
    (h : EngineCaller p live I respond rest S V E H a room m r old (pk := pk) at_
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
    (ret : Rested true (words (word n) (at_.script + 3) (word program.length) c) I vm pair
      main alt r x m at_.script (word sig.length) at_.cap s)
    (arrival : Arrival p H a (r 27) K vm pair main alt s.mem) (wide : ∀ y, I y → K y)
    (enough : 10000 * fee + spare ≤ H.room s.mem) :
    Served p lib (Judged r old ra (scriptCheck flags coins i tx)) (invoke s ra) := by
  obtain ⟨wit, some', space, input⟩ := h.nested_input only found U.1 ret arrival wide
  have cover := headless_covers arrival ret.separate wide
  have code : ∀ J heap, (∀ x, headless vm (taken vm pair K) x → J x ∧ heap x = s.mem x) →
      Linked p J heap (btcdRV64VerifyWitnessProgramBase, btcdRV64VerifyWitnessProgram) :=
    fun J heap same => ⟨verify.1, verify.2.1.mono fun x mem => (same x (cover.old x mem)).1,
      fun k lt => ((same _ (cover.old _ (verify.2.1.2 k lt))).2.trans
        (ret.same _ (verify.2.1.2 k lt))).trans (verify.2.2 k lt)⟩
  have filled : sig ≠ [] := by
    rw [only, (nested_shape found).2.1]
    exact List.cons_ne_nil _ _
  exact ((h.needs (grow := 0) (sign := 0) G ret arrival wide).later_nested_accepts code
    ⟨h.called (k := 0) ret arrival (ite_eq_right filled).symm deep
        (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right fee (h.given_good _).1) spare) enough)
        (.inr (nested_bare only found)) wide, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, input,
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

/-- The same if NewEngine got the hashes from its caller. -/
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
  exact h.runs_later_nested G verify deep copy rich ordered selected spent left right only lock
    found U p2sh active (h.rested ret) arrival (fun _ => id) enough

end EngineCaller

end BtcLean.Impl.ISA.RV64.NewEngine
