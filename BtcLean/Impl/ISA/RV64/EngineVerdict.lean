import BtcLean.Impl.ISA.RV64.EngineCalled
import BtcLean.Impl.ISA.RV64.LoopInput

/-!
  # The verdict of btcd's Execute on a new engine on RV64

  NewEngine returned an engine without a witness program. The caller then calls
  Execute.

  Checked claims:
  * The loop has all that it needs for the new engine.
  * Execute returns nil if and only if the Script rule accepts the spend. The scripts
    are arbitrary.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute (invoke)
open BtcLean.Impl.ISA.RV64.Loop
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script
open BtcLean.Serialize

/-- Execute has returned to its caller at `ra` with the verdict `ok`. A nil error is a
zero word. -/
def Judged (r : Nat → Word) (old ra : Word) (ok : Bool) (t : State) : Prop :=
  t.pc = ra &&& ~~~1 ∧ t.regs 2 = old + 200 ∧ t.regs 27 = r 27 ∧ (t.regs 10 = 0 ↔ ok = true)

variable {p : Permissions} {live I K : Word → Prop} {respond : State → Option State}
  {rest : State → State → Prop} {S V E : Service} {H : GoHeap} {a : StackArea}
  {room i count need fee spare depth cost inner e sum big grow sign : Nat} {m : Memory}
  {r : Nat → Word}
  {old ra vm pair main alt x : Word} {sig pk : List UInt8} {lib : Library} {flags : Script.Flags}
  {ctx : SpendContext} {s : State} {hash : Bool} {g : Fin 4 → Word} {coins : List Coin} {tx : Tx}
  {input : TxIn} {coin : Coin}
  {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count sig.length}

/-- The number of the first script that is not empty. -/
theorem given_first (script cap : Word) (r : Nat → Word) :
    nextIndex (given sig pk script cap r) 0 2 = if sig = [] then 1 else 0 := by
  by_cases nil : sig = [] <;> simp [nextIndex, given, nil]

namespace EngineCaller

/-- Both scripts are short and parse. -/
theorem given_good
    (h : EngineCaller p live I respond rest S V E H a room m r old (pk := pk) at_ flags ctx)
    (k : Nat) : (given sig pk at_.script at_.cap r k).1.length ≤ 10000 ∧
      Spend.Parses (given sig pk at_.script at_.cap r k).1 := by
  unfold given
  split
  · exact ⟨h.short.1, h.unlocking.valid⟩
  · exact ⟨h.short.2, h.locking.valid⟩

/-- The loop has all that it needs. -/
theorem needs
    (h : EngineCaller p live I respond rest S V E H a room m r old (pk := pk) at_ flags ctx)
    (G : Supplies p lib H S V E ctx.tx.body depth cost inner e sum fee need)
    (ret : Rested hash g I vm pair main alt r x m at_.script (word sig.length)
      at_.cap s) (arrival : Arrival p H a (r 27) K vm pair main alt s.mem)
    (wide : ∀ x, I x → K x := by exact fun _ mem => mem) :
    LoopNeeds (startJob p H flags ctx (spot vm pair main alt at_.script at_.cap)
      (given sig pk at_.script at_.cap r) (headless vm (taken vm pair K)) s.mem fee need grow sign)
      lib
        S V E ctx i
        (given sig pk at_.script at_.cap r) (bif hash then 1 else 0) depth cost inner e sum :=
  G.needs (h.inside ret arrival wide (headless_covers arrival ret.separate wide))
    ⟨arrival.engine.read, arrival.engine.write⟩ rfl
    ⟨show 2 < 2 ^ 61 by decide, ret.lined.2.1⟩ fun k _ => h.given_good k

/-- The return of Execute. -/
theorem judged {j : Job} {K : Turn} {ok : Bool} {u t : State}
    (h : EngineCaller p live I respond rest S V E H a room m r old (pk := pk) at_ flags ctx)
    (place : K.a = a ∧ K.g = r 27) (done : Loop.Returned j K ra (ok = true) u t) :
    Judged r old ra ok t := by
  refine ⟨done.pc, done.stack.trans ?_, done.thread.trans place.2, done.verdict⟩
  rw [place.1, h.area.1, BitVec.add_assoc]
  rfl

/-- The machine is at the call of Execute for a new engine without a witness program. -/
theorem input_call
    (h : EngineCaller p live I respond rest S V E H a (10000 * fee + spare) m r old (pk := pk) at_
      flags ctx)
    (some' : sig = [] → pk ≠ []) (deep : need + 256 ≤ a.depth)
    (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ big)
    (rich : 10521 * fee + H.charge 96 + 8 * H.charge 24 + big ≤ spare)
    (ret : Rested hash (fun _ => 0) I vm pair main alt r x m at_.script (word sig.length)
      at_.cap s) (arrival : Arrival p H a (r 27) I vm pair main alt s.mem)
    (left : 10000 * fee + spare ≤ H.room s.mem) :
    InputCall (startJob p H flags ctx (spot vm pair main alt at_.script at_.cap)
        (given sig pk at_.script at_.cap r) (headless vm (taken vm pair I)) s.mem fee need)
      (given sig pk at_.script at_.cap r) (opening a (r 27) vm pair I spare) ra big
        (invoke s ra) where
  called := h.called ret arrival (given_first at_.script at_.cap r) deep
    (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right fee (h.given_good _).1) spare) left)
    (.inl rfl)
  list := ⟨rfl, rfl, some'⟩
  fresh := ⟨rfl, rfl⟩
  plain := ret.fields.program 1
  cap := (congrArg (readLE s.mem · 8) (BitVec.add_assoc vm 128 16)).symm.trans
    ret.fields.list.1.2.2
  records := ⟨arrival.list.read.1, fun k lt => ⟨arrival.list.read.2 k lt, .inr (.inl
    (hits_offset (a := pair) (n := 48) lt))⟩⟩
  top := h.area.2
  copy := copy
  rich := by
    have := Nat.mul_le_mul_right fee h.short.2
    change pk.length * fee + (520 * fee + 3 * H.charge 24 + (H.charge 24 + (H.charge 24 +
      H.charge 24) + fee + H.charge 96 + H.charge 24)) + H.charge 24 + big ≤ spare
    omega

/-- Execute agrees with the full Script check on every engine without a witness
program. If the witness rule is on, then the spend has no witness and no witness
program. -/
theorem judges
    (h : EngineCaller p live I respond rest S V E H a (10000 * fee + spare) m r old (pk := pk) at_
      flags ⟨coins.map Coin.output, i, tx⟩)
    (G : Supplies p lib H S V E tx.body depth cost inner e sum fee need)
    (deep : need + 256 ≤ a.depth) (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ big)
    (rich : 10521 * fee + H.charge 96 + 8 * H.charge 24 + big ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : sig = input.scriptSig.code.val) (right : pk = coin.output.scriptPubKey.code.val)
    (some' : sig = [] → pk ≠ [])
    (push : (flags.p2sh && isPayToScriptHash pk) = true → isPushOnly sig = true)
    (bare : flags.witness = false ∨ tx.inputWitness i = [] ∧ witnessProgram? pk = none ∧
      (isPayToScriptHash pk = true → ∀ redeem tail, eval flags .base
        (SpendContext.signatureChecker ⟨coins.map Coin.output, i, tx⟩ none none) 0 sig [] =
          .ok (redeem :: tail) → witnessProgram? redeem = none))
    (ret : Built (flags.p2sh && isPayToScriptHash pk) (fun _ => 0) rest p live respond old vm pair
      main alt r m at_.script (word sig.length) at_.cap s) :
    Served p lib (Judged r old ra (scriptCheck flags coins i tx)) (invoke s ra) := by
  obtain ⟨arrival, enough⟩ := h.later _ _ _ _ _ _ _ ret
  have ret := h.rested ret
  exact ((h.needs (grow := 0) (sign := 0) G ret arrival).accepts
    (h.input_call some' deep copy rich ret arrival enough) ordered selected spent left right (by
      change (bif flags.p2sh && isPayToScriptHash pk then 1 else 0 : Word) =
        if flags.p2sh && isPayToScriptHash pk then 1 else 0
      cases flags.p2sh && isPayToScriptHash pk <;> rfl) push bare).mono
        fun _ done => h.judged ⟨rfl, rfl⟩ done

end EngineCaller

end BtcLean.Impl.ISA.RV64.NewEngine
