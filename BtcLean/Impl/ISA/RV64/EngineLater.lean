import BtcLean.Impl.ISA.RV64.EngineVerdict
import BtcLean.Impl.ISA.RV64.LoopLaterNative

/-!
  # The verdict of btcd's Execute on an engine with a later witness program on RV64

  NewEngine returned an engine with a native witness program whose version is not
  zero. The caller then calls Execute.

  Checked claims:
  * Execute returns nil if and only if the Script rule accepts the spend. The witness
    is arbitrary. Taproot spends are excluded.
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

variable {p : Permissions} {live I : Word → Prop} {respond : State → Option State}
  {rest : State → State → Prop} {S V E : Service} {H : GoHeap} {a : StackArea}
  {room i n count need fee spare depth cost inner e sum : Nat} {m : Memory} {r : Nat → Word}
  {old ra vm pair main alt : Word} {sig pk program : List UInt8} {lib : Library}
  {flags : Script.Flags} {ctx : SpendContext} {s : State} {coins : List Coin} {tx : Tx}
  {input : TxIn} {coin : Coin}
  {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count sig.length}

namespace EngineCaller

/-- The memory after `NewEngine` holds the witness of the input. -/
theorem input_slice {hash : Bool} {g : Fin 4 → Word}
    (h : EngineCaller p live I respond rest S V E H a room m r old (pk := pk) at_ flags ctx)
    (ret : Built hash g rest p live respond old vm pair main alt r m at_.script (word sig.length)
      at_.cap s) (arrival : Arrival p H a (r 27) I vm pair main alt s.mem) :
    ∃ wit some' space, InputSlice p vm i wit some' space (taken vm pair I) s.mem := by
  have checks := (h.inside ret arrival (fun _ => id) (taken_covers fun _ => id)).checks
  have whole (v : Word) : v = word v.toNat := by rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have slot : vm + 8 + 8 = vm + 16 := BitVec.add_assoc vm 8 8
  have index := checks.index
  have seen : Span (Seen p (taken vm pair I)) (vm + 72) 8 :=
    ⟨checks.own.1.1, fun k lt => ⟨(arrival.engine.read.field 72 8 (by decide)).2 k lt,
      checks.own.1.2 k lt⟩⟩
  exact ⟨_, _, _, checks.tx, checks.lined, ⟨seen, index.1, slot ▸ index.2.2⟩, rfl, whole _,
    whole _⟩

/-- The engine and the memory hold the program and the witness of the input. -/
theorem later_input
    (h : EngineCaller p live I respond rest S V E H a room m r old (pk := pk) at_ flags ctx)
    (found : witnessProgram? pk = some (n, program)) (later : n ≠ 0)
    (ret : Built false (words (word n) (r 10 + 2) (word program.length) (r 12 + -2)) rest p live
      respond old vm pair main alt r m at_.script (word sig.length) at_.cap s)
    (arrival : Arrival p H a (r 27) I vm pair main alt s.mem) :
    ∃ wit some' space, LaterInput p vm i (r 10 + 2) program n wit some' space (taken vm pair I)
      s.mem := by
  obtain ⟨wit, some', space, held⟩ := h.input_slice ret arrival
  obtain ⟨shape, -, many, -⟩ := later_shape found later
  have size : pk.length = program.length + 2 := by rw [shape]; rfl
  have low := (h.locking.access.lookup 0 (by omega)).2.2.1.1
  have two : (r 10 + 2).toNat = (r 10).toNat + 2 := by
    rw [BitVec.toNat_add]
    change ((r 10).toNat + 2) % 2 ^ 64 = _
    omega
  refine ⟨wit, some', space, held,
    ⟨ret.fields.program 1, ret.fields.program 2, ret.fields.program 0⟩, fun nil => ?_, ?_⟩
  · rw [nil] at two
    exact absurd two (by change (0 : Nat) ≠ _; omega)
  · refine ⟨by omega, fun k lt => ?_⟩
    have := (h.locking.access.lookup (2 + k) (by omega)).2.2.1.2 (2 + k) (by omega)
    have mine := h.scripts.2.2 (2 + k) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at this mine
    exact ⟨this, .inl mine⟩

/-- Execute agrees with the full Script check on every engine with a native witness
program of a later version. -/
theorem judges_later
    (h : EngineCaller p live I respond rest S V E H a (10000 * fee + spare) m r old (pk := pk) at_
      flags ⟨coins.map Coin.output, i, tx⟩)
    (G : Supplies p lib H S V E tx.body depth cost inner e sum fee need)
    (verify : Linked p I m (btcdRV64VerifyWitnessProgramBase, btcdRV64VerifyWitnessProgram))
    (deep : need + 256 ≤ a.depth) (rich : laterBudget H ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : sig = input.scriptSig.code.val) (right : pk = coin.output.scriptPubKey.code.val)
    (none' : sig = []) (found : witnessProgram? pk = some (n, program))
    (U : Unstarted flags n program false) (active : flags.witness = true)
    (ret : Built false (words (word n) (r 10 + 2) (word program.length) (r 12 + -2)) rest p live
      respond old vm pair main alt r m at_.script (word sig.length) at_.cap s) :
    Served p lib (Judged r old ra (scriptCheck flags coins i tx)) (invoke s ra) := by
  obtain ⟨arrival, enough⟩ := h.later _ _ _ _ _ _ _ ret
  obtain ⟨wit, some', space, input⟩ := h.later_input found U.1 ret arrival
  have cover := headless_covers arrival ret.separate fun _ => id
  have code : ∀ J heap, (∀ x, headless vm (taken vm pair I) x → J x ∧ heap x = s.mem x) →
      Linked p J heap (btcdRV64VerifyWitnessProgramBase, btcdRV64VerifyWitnessProgram) :=
    fun J heap same => ⟨verify.1, verify.2.1.mono fun x mem => (same x (cover.old x mem)).1,
      fun k lt => ((same _ (cover.old _ (verify.2.1.2 k lt))).2.trans
        (h.same ret _ (verify.2.1.2 k lt))).trans (verify.2.2 k lt)⟩
  exact ((h.needs G ret arrival).later_accepts code
    ⟨h.called ret arrival (by rw [none']; rfl) deep
        (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right fee (h.given_good _).1) spare) enough)
        (.inr (later_bare found U.1)), ⟨rfl, rfl, none'⟩, ⟨rfl, rfl⟩, input, h.area.2, rich⟩
    ordered selected spent left right found U active).mono fun _ done => h.judged ⟨rfl, rfl⟩ done

end EngineCaller

end BtcLean.Impl.ISA.RV64.NewEngine
