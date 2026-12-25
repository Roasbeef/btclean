import BtcLean.Impl.ISA.RV64.KeyPathOpened

/-!
  # The call of verifyWitnessProgram for a key spend on RV64

  Step has called verifyWitnessProgram for a witness of one signature and at
  most one annex.

  Checked claims:
  * Every run returns to Step. The error is nil exactly if checkSchnorrSignature
    of Script accepts the signature under the key.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Execute (base)
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner inner)
open BtcLean.Impl.ISA.RV64.Taproot (KeySpend)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (upper)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Taproot (annex?)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop} {m heap : Memory}
  {old g vm pair main data cap wit : Word} {depth below e fee most : Nat} {s : State}
  {ctx : SpendContext} {witness : List (List UInt8)} {key sig : List UInt8}

/-- The arguments of the key spend are unchanged. -/
theorem passed_kept (get : ∀ off k, 72 ≤ off ∧ off + k ≤ 120 ∨ 392 ≤ off ∧ off + k ≤ 416 →
      readLE heap (vm + word off) k = readLE m (vm + word off) k)
    (item : ∀ off, off + 8 ≤ 24 → readLE heap (wit + word off) 8 = readLE m (wit + word off) 8) :
    ∀ k ∈ [10, 11, 12, 13, 14, 15, 16, 17, 8, 9, 19, 20],
      passed heap vm wit k = passed m vm wit k := by
  have item0 : readLE heap wit 8 = readLE m wit 8 := by simpa [word] using item 0 (by decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨get 392 8 (by decide), get 400 8 (by decide), get 408 8 (by decide), item0,
    item 8 (by decide), item 16 (by decide), rfl, get 72 8 (by decide), get 104 8 (by decide),
    get 112 8 (by decide), get 96 8 (by decide), get 88 8 (by decide)⟩

/-- The caller gets the verdict of the key spend. -/
theorem keyCalled (h : KeyOpened p lib H I m old g vm pair main data cap wit depth below e fee most
      ctx witness key sig)
    (call : Called p H ⟨base old, depth, 392⟩ g I vm wit witness.length
      (keyCost H fee (annex? witness)) m s) :
    Served p lib (fun t => ∃ o, KeyPassed p H ⟨base old, depth, 40⟩ g
      (fun x => I x ∨ upper ⟨base old, depth, 392⟩ x) vm o (btcdRV64EngineStepBase + 768)
      (keyCost H fee (annex? witness))
      (ctx.checkSchnorrSignature (annex? witness) none sig key = .ok ()) s.mem t) s := by
  have wide : ∀ x, Head I vm x → Wide (fun x => I x ∨ upper ⟨base old, depth, 392⟩ x) vm x := by
    rintro x (mem | mem)
    · exact .inl (.inl mem)
    refine .inr ?_
    change (x - (vm + 8)).toNat < 64 at mem
    change (x - vm).toNat < 424
    rw [show x - vm = x - (vm + 8) + 8 by
      rw [sub_add_eq_sub_sub, sub_add_cancel], BitVec.toNat_add,
      show BitVec.toNat (8 : Word) = 8 from rfl]
    omega
  have more : ∀ x, I x → I x ∨ upper ⟨base old, depth, 392⟩ x := fun _ => .inl
  have same : ∀ x, I x → s.mem x = m x := fun x mem => call.head x (.inl mem)
  have now {b : Word × Array (BitVec 8)} (l : Linked p I m b) :
      Linked p (fun x => I x ∨ upper ⟨base old, depth, 392⟩ x) s.mem b := l.move more same
  have get (off k : Nat)
      (fits : off + k ≤ 440 ∧ (off + k ≤ 152 ∨ 384 ≤ off)) :
      readLE s.mem (vm + word off) k = readLE m (vm + word off) k := call.field off k fits.1 fits.2
  have both : ∀ x, p.readable x ∧ Head I vm x → s.mem x = m x := fun x h => call.head x h.2
  have row : TxRead.entry s.mem (vm + 8 + 8) ctx.index = TxRead.entry m (vm + 8 + 8) ctx.index :=
    entry_kept both h.args.tx h.args.index.2
  have some_ : 0 < witness.length := by rcases h.shape with one | ⟨two, -⟩ <;> omega
  have deep := h.deep
  have fit := passed_kept (heap := s.mem) (m := m) (vm := vm) (wit := wit)
    (fun off k part => get off k (by omega)) fun off fits =>
      Taproot.read_kept same ((h.rows.mono fun _ h => h.2).field off 8 (by omega))
  have spent : readLE s.mem (TxRead.entry m (vm + 8 + 8) ctx.index + 64) 8 = wit :=
    (TxRead.Spans.keep both ((h.args.tx.input _ h.args.index.2).field 64 8 (by decide))).trans
      h.table
  refine keyRun (e := e) (fee := fee) (most := most) (depth := depth) (ctx := ctx)
    (witness := witness) (key := key) (sig := sig) (wit := wit) (S := base old) (D := depth)
    (link := btcdRV64EngineStepBase + 768) (cap := s.regs 13)
    ((now h.program).move (fun _ => .inl) fun _ _ => rfl)
    ((now h.spends).move (fun _ => .inl) fun _ _ => rfl)
    (h.build.carry (fun x mem => .inl (more x mem)) same (by omega)) call.pc call.frame
    call.cached call.owned h.aligned.1 h.deep call.stack call.thread call.link (by decide)
    ⟨call.args.1, call.args.2.1, call.args.2.2, rfl⟩ ⟨rfl, (get 400 8 (by decide)).trans h.found.2⟩
    (by rw [show readLE s.mem (vm + 392) 8 = _ from get 392 8 (by decide)]; exact h.found.1)
    ((get 384 8 (by decide)).trans h.version) ((get 82 1 (by decide)).trans h.unmarked) ?_
    (h.rows.mono fun x h => ⟨h.1, .inl (.inl h.2)⟩) h.rowsAligned h.shape
    (h.args.kept call.head wide fit) row spent
    call.room
  have := get 0 4 (by decide)
  have active := h.active
  rw [show vm + word 0 = vm from BitVec.add_zero _] at this active
  rw [this]
  exact active

end BtcLean.Impl.ISA.RV64.WitnessKeyPath
