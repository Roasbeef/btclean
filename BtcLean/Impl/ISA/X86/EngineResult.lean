import BtcLean.Impl.ISA.X86.NewEngine
import BtcLean.Impl.ISA.X86.ErrorRuntime
import BtcLean.Impl.ISA.Spend.Empty
import BtcLean.Impl.ISA.Spend.Box

/-!
  # x86-64 constructor rejection before Execute

  The two scripts are empty, so the constructor rejects before
  inspecting witness data. The only external transition is a call
  to runtime.convT to copy the local error value.

  Checked claims:
  * The continuation restores the caller and returns a nil engine
    with the linked error table and the allocated data pointer.
  * Given sufficient stack and a successful conversion, the rejection
    agrees with the specification regardless of the Execute continuation.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 16384

variable {p : Permissions} {r : Nat → Word} {m : Memory} {sp ra : Word} {fs bp : Word} {f : Flags}

/-- After boxing, the constructor retires its return with a nil engine,
the linked error table and the allocated copy of the error. -/
theorem leave (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (stack : r 4 = sp + 8) (saved : readLE m (sp + 192) 8 = bp)
    (address : readLE m (sp + 200) 8 = ra) (canonical : ra.toNat < 2 ^ 47)
    (frame : UserSpan p.readable (sp + 192) 8)
    (link : UserSpan p.readable (sp + 200) 8) :
    RunToRet (some p) ⟨btcdAMD64NewEngineBase + 223, r, f, m, fs⟩ (fun t =>
      t.pc = ra ∧ t.regs 4 = sp + 208 ∧ t.regs 5 = bp ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = m ∧
      t.regs 0 = 0 ∧ t.regs 3 = btcdAMD64ErrorITabBase ∧ t.regs 1 = r 0) := by
  have ex₁ : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size) :=
    Need.some.mpr ex
  x86_block mapped
  rw [stack, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
  have target : (readLE m (sp + 200) 8).toNat < 2 ^ 47 := by rwa [address]
  exact ⟨frame, link, target, address, rfl, saved⟩

/-- The one allowed runtime call copies an arbitrary error object and
restores the Go caller. It must start in the mapped conversion helper
and can only be invoked on a reached state with readable arguments. -/
def Runtime (p : Permissions) (respond : State → Option State)
    (protect : Word → Prop) (start : State) : Prop :=
  ∀ s, CheckedTrace p start s → s.pc = btcdAMD64ConvTBase →
    Mapped btcdAMD64ConvTBase btcdAMD64ConvT s.mem →
    s.regs 0 = errorType btcdAMD64ErrorITab →
    UserSpan p.readable (s.regs 3) 24 →
    UserSpan p.readable (s.regs 4) 8 → s.regs 46 = 0 → s.regs 47 = 0 →
    ∃ t, respond s = some t ∧ Next.Resumes protect s t ∧
      Spend.Copies protect (fun a => a.toNat < 2 ^ 47 ∧ p.readable a) s.mem t.mem
        (s.regs 4) (s.regs 3) (t.regs 0)

/-- A rejected spend returns the linked nonzero error interface and
its data. The caller skips Execute for every possible continuation. -/
def Rejected (protect : Word → Prop) (m : Memory) (r : Nat → Word)
    (sp fs : Word) (verdict : Bool) (t : State) : Prop :=
  t.pc = readLE m (r 4) 8 ∧ t.regs 4 = r 4 + 8 ∧ t.regs 5 = r 5 ∧
  t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
  t.regs 0 = 0 ∧ t.regs 3 = btcdAMD64ErrorITabBase ∧ t.regs 1 ≠ 0 ∧
  Mapped btcdAMD64ErrorITabBase btcdAMD64ErrorITab t.mem ∧
  DisjointRead sp 296 (t.regs 1) 24 ∧
  Spend.ErrorAt t.mem (t.regs 1) 10 0xad607b 44 ∧
  (∀ a n, Span protect a n → DisjointRead sp 296 a n → readLE t.mem a n = readLE m a n) ∧
  ∀ execute : Word → Bool, (if t.regs 3 = 0 then execute (t.regs 0) else false) = verdict

open BtcLean.Script in
/-- On a represented spend with both scripts empty, NewEngine calls
only the mapped conversion helper and retires a checked return to its
caller. The observed rejection agrees with scriptCheck. -/
theorem returns_empty {flags : BtcLean.Script.Flags} {coins : List Coin}
    {i : Nat} {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pkScript : coin.output.scriptPubKey.code.val = [])
    (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (safe : DisjointRead sp 296 btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (write : UserSpan p.writable sp 296)
    (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i tx.body.inputs.val.length 0)
    (pk : r 3 = 0)
    (stack : r 4 = sp + 200)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 136).toNat)
    (box : Mapped btcdAMD64ConvTBase btcdAMD64ConvT m)
    (boxSafe : DisjointRead sp 296 btcdAMD64ConvTBase btcdAMD64ConvT.size)
    (table : Mapped btcdAMD64ErrorITabBase btcdAMD64ErrorITab m)
    (tableSafe : DisjointRead sp 296 btcdAMD64ErrorITabBase btcdAMD64ErrorITab.size)
    (args : UserSpan p.readable (sp + 128) 24)
    (canonical : (readLE m (sp + 200) 8).toNat < 2 ^ 47)
    (zeroLo : r 46 = 0) (zeroHi : r 47 = 0)
    (slot : UserSpan p.readable sp 8)
    (saved : UserSpan p.readable (sp + 192) 8)
    (link : UserSpan p.readable (sp + 200) 8)
    {protect : Word → Prop} {respond : State → Option State}
    (code : Span protect btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (itab : Span protect btcdAMD64ErrorITabBase btcdAMD64ErrorITab.size)
    (caller : Span protect (sp + 192) 16)
    (runtime : Runtime p respond protect ⟨btcdAMD64NewEngineBase, r, f, m, fs⟩) :
    ∃ s t, CheckedTrace p ⟨btcdAMD64NewEngineBase, r, f, m, fs⟩ s ∧
      s.pc = btcdAMD64ConvTBase ∧ Mapped btcdAMD64ConvTBase btcdAMD64ConvT s.mem ∧
      respond s = some t ∧
      Returns p t (Rejected protect m r sp fs (scriptCheck flags coins i tx)) := by
  obtain ⟨_, s, path, pc, stack₀, _, g, segment, low, high, ty, obj, frame,
    ra₀, base, ret, num, ptr, len⟩ :=
    enter (f := f) (fs := fs) mapped ex safe write e pk stack guard room
  have callee := frame.mapped boxSafe box
  have inputAccess : UserSpan p.readable (s.regs 3) 24 := obj.symm ▸ args
  obtain ⟨t, response, resumes, copy⟩ :=
    runtime s path pc callee ty inputAccess (stack₀.symm ▸ slot)
      (low.trans zeroLo) (high.trans zeroHi)
  refine ⟨s, t, path, pc, callee, response, ?_⟩
  have value : Spend.ErrorAt s.mem (s.regs 3) 10 0xad607b 44 := by
    rw [obj]
    unfold Spend.ErrorAt
    rw [BitVec.add_assoc, BitVec.add_assoc]
    exact ⟨num, ptr, len⟩
  have fields := copy.fields value
  have nonzero := copy.1.1
  have separate := copy.2.2.1
  rw [stack₀] at separate
  obtain ⟨nextPC, nextSP, _, nextG, nextFs, nextLo, nextHi, kept⟩ := resumes
  have image := kept.mapped code (frame.mapped safe mapped)
  have valid := kept.mapped itab (frame.mapped tableSafe table)
  have stable := Spend.preserved frame kept
  have returnPC : t.pc = btcdAMD64NewEngineBase + 223 := by
    rw [nextPC, stack₀]
    simpa using ra₀
  have returnSP : t.regs 4 = sp + 8 := by rw [nextSP, stack₀]
  have oldBP : readLE t.mem (sp + 192) 8 = r 5 := by
    have savedBP := kept.read (caller.field 0 8 (by decide))
    rw [BitVec.add_zero] at savedBP
    exact savedBP.trans base
  have oldRA : readLE t.mem (sp + 200) 8 = readLE m (sp + 200) 8 := by
    have savedRA := kept.read (caller.field 8 8 (by decide))
    rw [BitVec.add_assoc] at savedRA
    exact savedRA.trans ret
  have finish := leave (f := t.flags) (fs := t.fsBase) image ex returnSP oldBP oldRA
    canonical saved link
  have identity :
      (⟨btcdAMD64NewEngineBase + 223, t.regs, t.flags, t.mem, t.fsBase⟩ : State) = t := by
    rw [← returnPC]
  rw [identity] at finish
  obtain ⟨before, after, rest, decoded, step, back, restored, bp, goroutine,
    segmentOut, lo, hi, mem, nil, tab, data⟩ := finish
  refine ⟨before, after, rest, decoded, step, ?_⟩
  rw [Spend.scriptCheck_empty flags ordered selected spent sig pkScript]
  unfold Rejected
  rw [mem, tab, data, stack]
  rw [BitVec.add_assoc]
  refine ⟨back, restored, bp, goroutine.trans (nextG.trans g),
    segmentOut.trans (nextFs.trans segment), lo.trans (nextLo.trans (low.trans zeroLo)),
    hi.trans (nextHi.trans (high.trans zeroHi)), nil, rfl, nonzero, valid, separate,
    fields, stable, ?_⟩
  intro execute
  exact ite_eq_right (by decide)

end BtcLean.Impl.ISA.X86.NewEngine
