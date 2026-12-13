import BtcLean.Impl.ISA.RV64.NewEngine
import BtcLean.Impl.ISA.RV64.ErrorRuntime
import BtcLean.Impl.ISA.Spend.Empty
import BtcLean.Impl.ISA.Spend.Box

/-!
  # RV64 constructor rejection before Execute

  The two scripts are empty, so the constructor rejects before
  inspecting witness data. The only external transition is a call
  to runtime.convT to copy the local error value.

  Checked claims:
  * The continuation restores the caller and returns a nil engine
    with the linked error table and the allocated data pointer.
  * Given sufficient stack and a successful conversion, the rejection
    agrees with the specification regardless of the Execute continuation.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 16384

variable {p : Permissions} {r : Nat → Word} {m : Memory} {sp ra : Word}

/-- After boxing, the constructor retires its return with a nil engine,
the linked error table and the allocated copy of the error. -/
theorem leave (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (stack : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64NewEngineBase + 192, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 200 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = 0 ∧ t.regs 11 = btcdRV64ErrorITabBase ∧ t.regs 12 = r 10) := by
  have ex₁ : Need (some p)
      (fun p => TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [stack, saved]
  exact ⟨link, even, rfl, trivial⟩

/-- The one allowed runtime call copies an arbitrary error object and
restores the Go caller. It must start in the mapped conversion helper
and can only be invoked on a reached state with readable arguments. -/
def Runtime (p : Permissions) (respond : State → Option State)
    (protect : Word → Prop) (start : State) : Prop :=
  ∀ s, CheckedTrace p start s → s.pc = btcdRV64ConvTBase →
    Mapped btcdRV64ConvTBase btcdRV64ConvT s.mem →
    s.regs 10 = errorType btcdRV64ErrorITab →
    Span p.readable (s.regs 11) 24 →
    ∃ t, respond s = some t ∧ Next.Resumes protect s t ∧
      Spend.Copies protect p.readable s.mem t.mem
        (s.regs 2) (s.regs 11) (t.regs 10)

/-- A rejected spend returns the linked nonzero error interface and
its data. The caller skips Execute for every possible continuation. -/
def Rejected (protect : Word → Prop) (m : Memory) (r : Nat → Word)
    (sp : Word) (verdict : Bool) (t : State) : Prop :=
  t.pc = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
  t.regs 10 = 0 ∧ t.regs 11 = btcdRV64ErrorITabBase ∧ t.regs 12 ≠ 0 ∧
  Mapped btcdRV64ErrorITabBase btcdRV64ErrorITab t.mem ∧
  DisjointRead sp 296 (t.regs 12) 24 ∧
  Spend.ErrorAt t.mem (t.regs 12) 10 0x5ae763 44 ∧
  (∀ a n, Span protect a n → DisjointRead sp 296 a n → readLE t.mem a n = readLE m a n) ∧
  ∀ execute : Word → Bool, (if t.regs 11 = 0 then execute (t.regs 10) else false) = verdict

open BtcLean.Script in
/-- On a represented spend with both scripts empty, NewEngine calls
only the mapped conversion helper and retires a checked return to its
caller. The observed rejection agrees with scriptCheck. -/
theorem returns_empty {flags : BtcLean.Script.Flags} {coins : List Coin}
    {i : Nat} {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pkScript : coin.output.scriptPubKey.code.val = [])
    (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (safe : DisjointRead sp 296 btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (jump : Mapped btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline m)
    (jumpEx : TextAccess p btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline.size)
    (jumpSafe : DisjointRead sp 296 btcdRV64ConvTTrampolineBase
      btcdRV64ConvTTrampoline.size)
    (write : Span p.writable sp 296)
    (aligned : sp.toNat % 8 = 0)
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i tx.body.inputs.val.length 0)
    (pk : r 11 = 0)
    (stack : r 2 = sp + 200)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat)
    (box : Mapped btcdRV64ConvTBase btcdRV64ConvT m)
    (boxSafe : DisjointRead sp 296 btcdRV64ConvTBase btcdRV64ConvT.size)
    (table : Mapped btcdRV64ErrorITabBase btcdRV64ErrorITab m)
    (tableSafe : DisjointRead sp 296 btcdRV64ErrorITabBase btcdRV64ErrorITab.size)
    (args : Span p.readable (sp + 136) 24)
    (even : r 1 &&& ~~~1 = r 1) (link : DataAccess p.readable sp 8)
    {protect : Word → Prop} {respond : State → Option State}
    (code : Span protect btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (itab : Span protect btcdRV64ErrorITabBase btcdRV64ErrorITab.size)
    (caller : Span protect sp 8)
    (runtime : Runtime p respond protect ⟨btcdRV64NewEngineBase, r, m⟩) :
    ∃ s t, CheckedTrace p ⟨btcdRV64NewEngineBase, r, m⟩ s ∧
      s.pc = btcdRV64ConvTBase ∧ Mapped btcdRV64ConvTBase btcdRV64ConvT s.mem ∧
      respond s = some t ∧
      Returns p t (Rejected protect m r sp (scriptCheck flags coins i tx)) := by
  obtain ⟨s, path, pc, ra₀, stack₀, g, ty, obj, frame,
    ret, num, ptr, len⟩ :=
    enter mapped ex safe jump jumpEx jumpSafe write aligned e pk stack guard room
  have callee := frame.mapped boxSafe box
  have inputAccess : Span p.readable (s.regs 11) 24 := obj.symm ▸ args
  obtain ⟨t, response, resumes, copy⟩ :=
    runtime s path pc callee ty inputAccess
  refine ⟨s, t, path, pc, callee, response, ?_⟩
  have value : Spend.ErrorAt s.mem (s.regs 11) 10 0x5ae763 44 := by
    rw [obj]
    unfold Spend.ErrorAt
    rw [BitVec.add_assoc, BitVec.add_assoc]
    exact ⟨num, ptr, len⟩
  have fields := copy.fields value
  have nonzero := copy.1.1
  have separate := copy.2.2.1
  rw [stack₀] at separate
  obtain ⟨nextPC, nextSP, nextG, kept⟩ := resumes
  have image := kept.mapped code (frame.mapped safe mapped)
  have valid := kept.mapped itab (frame.mapped tableSafe table)
  have stable := Spend.preserved frame kept
  have returnPC : t.pc = btcdRV64NewEngineBase + 192 := nextPC.trans ra₀
  have returnSP := nextSP.trans stack₀
  have saved : readLE t.mem sp 8 = r 1 := by
    rw [kept.read caller]
    simpa using ret
  have finish := leave image ex returnSP saved even link
  have identity : (⟨btcdRV64NewEngineBase + 192, t.regs, t.mem⟩ : State) = t := by
    rw [← returnPC]
  rw [identity] at finish
  obtain ⟨before, after, rest, decoded, step, back, restored, goroutine,
    mem, nil, tab, data⟩ := finish
  refine ⟨before, after, rest, decoded, step, ?_⟩
  rw [Spend.scriptCheck_empty flags ordered selected spent sig pkScript]
  unfold Rejected
  rw [mem, tab, data, stack]
  refine ⟨back, restored, goroutine.trans (nextG.trans g),
    nil, rfl, nonzero, valid, separate,
    fields, stable, ?_⟩
  intro execute
  exact ite_eq_right (by decide)

end BtcLean.Impl.ISA.RV64.NewEngine
