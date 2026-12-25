import BtcLean.Impl.ISA.RV64.ExecuteCheckSigBack
import BtcLean.Impl.ISA.RV64.ExecuteSequence
import BtcLean.Impl.ISA.RV64.ScriptHashAdvanced
import BtcLean.Impl.ISA.RV64.ScriptHashLock

/-!
  # The loop runs an opcode of a script on RV64, with the Go heap

  Checked claims:
  * A data push keeps the premises of the loop.
  * So does the return of a handler that writes only its frame, the top of the
    stack and free memory.
  * The loop then calls Step for the next opcode.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.SavedStack
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {I live J : Word → Prop} {m before heap : Memory}
  {old g vm pair main ra data cap index : Word} {bytes rest : List UInt8} {t step h : State}
  {depth pos d e ordinal count cost same spent reach : Nat} {token : Script.Token}

/-- The state after an opcode refers to any memory only for the inputs. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Execute.PushAfter.rebase {n : Nat}
    (after : PushAfter live m old vm main ra g data index bytes pos n d ordinal count t) :
    PushAfter J t.mem old vm main ra g data index bytes pos n d ordinal count t :=
  { after with kept := fun _ _ _ _ => rfl }

/-- A data push. -/
theorem pushAdvance (w : World p H I m old g vm pair main depth)
    (script : ParseInput p I m old g data cap bytes)
    (ready : PushReady (Wide H I old) m old vm main ra g data index bytes pos
      cap.toNat d ordinal count t)
    (valid : ScriptIndex index) (space : d < 1003) (size : bytes.length ≤ 10000)
    (inside : pos < bytes.length) (whole : Spend.Parses (bytes.drop pos))
    (parsed : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest))
    (lo : 1 ≤ token.opcode.toNat) (hi : token.opcode.toNat ≤ 78)
    (bounded : token.data.length ≤ 520) :
    CheckedArrives p t (fun u =>
      Advanced p H I m t.mem old g vm pair main ra data index bytes depth (pos + token.byteSize)
        cap.toNat (d + 1) ordinal count 0 d u ∧
      PushItem p (Wide H I old) m old main data d pos cap.toNat token u.mem) := by
  have script1 : ParseInput p (Wide H I old) m old g data cap bytes :=
    script.rebase (fun _ _ => rfl) fun _ => Wide.input
  obtain ⟨-, -, u, path, after, item, prior, -, kept, saved⟩ :=
    ready.pushKept valid (w.wide script) script1 space size inside whole parsed lo hi bounded
  obtain ⟨frame, grown, w1⟩ := w.stepped after.kept script
  exact ⟨u, path, ⟨after.rebase, w1, frame, grown, kept, saved, prior⟩, item⟩

/-- The loop calls Step for the next opcode. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Execute.World.next
    (w : World p H I t.mem old g vm pair main depth)
    (after : PushAfter live m old vm main ra g data index bytes pos cap.toNat
      d ordinal count t)
    (script : ParseInput p I t.mem old g data cap bytes)
    (size : bytes.length ≤ 10000) (inside : pos < bytes.length) (bound : d ≤ 1000) :
    CheckedArrives p t (fun u => u.mem = storeLE 8 t.mem (vm + 160) (word (ordinal + 1)) ∧
      PushReady (Wide H I old) t.mem old vm main ra g data index bytes pos cap.toNat d
        (ordinal + 1) count u) := by
  have env := w.wide script
  have script1 : ParseInput p (Wide H I old) t.mem old g data cap bytes :=
    script.rebase (fun _ _ => rfl) fun _ => Wide.input
  obtain ⟨_, _, path, _, last, _, _, _, _, _, _, stored, u, go, mem, ready⟩ :=
    after.rebase.nextStep script1 env.setup env.images env.parser env.held.engine env.clear size
      inside bound
  exact ⟨u, (path.tail last).trans go, mem.trans stored, ready⟩

/-- The dispatcher's frame starts 176 bytes below Step's. -/
theorem dispatch_below : dispatchBase old = base old - word 176 := by
  simp only [dispatchBase, base, word]
  bv_omega

private theorem above (y : Word) (i k : Nat) :
    y + word i - (y - word k) = word (k + i) := by
  rw [show word (k + i) = word k + word i from BitVec.ofNat_add _ _]
  grind

/-- A byte outside the engine is not in the stack length. -/
theorem length_apart {x : Word} (h : DisjointRead vm 440 x 1) :
    8 ≤ (x - (vm + 296)).toNat := by
  have h := h.storeField 296 8 (by decide) 0 Nat.one_pos
  rwa [show x + BitVec.ofNat 64 0 = x from BitVec.add_zero x] at h

/-- A byte outside the stack is in no slot. -/
theorem slot_apart {x : Word} (lt : e < 1003) (gap : DisjointRead main (24 * 1003) x 1) :
    24 ≤ (x - StackPush.slot main e).toNat := by
  have h := gap.storeField (24 * e) 24 (by omega) 0 Nat.one_pos
  rwa [show x + BitVec.ofNat 64 0 = x from BitVec.add_zero x] at h

/-- A handler that writes only `reach` bytes below the dispatcher, 48 bytes
above, the length, the slots from `e` on and free memory keeps what its callers
need. -/
theorem callersKeptBelow (w : World p H I m old g vm pair main depth) (deep : 176 + reach ≤ depth)
    (lt : e ≤ 1003) (apart : DisjointRead main (24 * 1003) vm 440)
    (kept : ∀ x, I x → heap x = m x)
    (link : readLE heap (dispatchBase old) 8 = readLE m (dispatchBase old) 8)
    (rest : ∀ x, H.Safe (dispatchBase old) m x →
      reach + 48 ≤ (x - (dispatchBase old - word reach)).toNat → 8 ≤ (x - (vm + 296)).toNat →
      (∀ j, e ≤ j → j < 1003 → 24 ≤ (x - StackPush.slot main j).toNat) → heap x = m x) :
    CallersKept I old vm m heap ∧
      (∀ off n : Nat, off + n ≤ 440 → off + n ≤ 296 ∨ 304 ≤ off →
        readLE heap (vm + word off) n = readLE m (vm + word off) n) ∧
      PriorSlots main e m heap := by
  have low := w.frame.held.deep
  dsimp only at low
  have place : (dispatchBase old).toNat = (base old).toNat - 176 := by
    rw [dispatch_below, StackArea.below_nat (by omega)]
  have item {x : Word} (gap : DisjointRead main (24 * 1003) x 1) (j : Nat) (_ : e ≤ j)
    (lt : j < 1003) := slot_apart lt gap
  have read {b : Word} {off n size : Nat} (span : b.toNat + size ≤ 2 ^ 64) (fits : off + n ≤ size)
      (same : ∀ i, off ≤ i → i < off + n → heap (b + word i) = m (b + word i)) :
      readLE heap (b + word off) n = readLE m (b + word off) n := by
    refine Taproot.read_kept (P := fun x => ∃ i, off ≤ i ∧ i < off + n ∧ x = b + word i) ?_
      ⟨?_, fun j hj => ⟨off + j, by omega, by omega, ?_⟩⟩
    · rintro x ⟨i, lo, hi, rfl⟩
      exact same i lo hi
    · rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · rw [word, word, BitVec.ofNat_add, BitVec.add_assoc]
  have far (x : Word) (gap : reach + 48 ≤ (x - (base old - word (176 + reach))).toNat) :
      reach + 48 ≤ (x - (dispatchBase old - word reach)).toNat := by
    rwa [show dispatchBase old - word reach = base old - word (176 + reach) by
      rw [dispatch_below, BitVec.sub_sub, word, word, word, ← BitVec.ofNat_add]]
  have least : (dispatchBase old).toNat ≤ (base old).toNat := by rw [place]; omega
  have engine (off n : Nat) (fits : off + n ≤ 440) (gap : off + n ≤ 296 ∨ 304 ≤ off) :
      readLE heap (vm + word off) n = readLE m (vm + word off) n := by
    refine read (size := 440) w.engine.read.1 fits fun i lo' hi' => ?_
    refine rest _ ((w.engine.safe.2 i (by omega)).deeper least) (far _
      (w.frame.held.off_low (w.engine.off.2 i (by omega)) (k := 176 + reach) (n := reach + 48) deep
        (by dsimp only; omega))) ?_ (item (apart.field i 1 (by omega)))
    simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
    omega
  refine ⟨⟨link, fun off n lo hi => ?_, fun off n fits gap => engine off n fits (by omega),
    fun b n span away => Taproot.read_kept (P := I) kept span⟩, engine, fun i hi off fits => ?_⟩
  · have f := w.frame.callee (k := 176) (d := 0) (top := 568) (by dsimp only; omega)
      (show 568 ≤ 176 + 392 by decide) (by decide)
    have own := w.engine.callee w.frame (k := 176) (d := 0) (top := 568) (by dsimp only; omega)
      (show 568 ≤ 176 + 392 by decide)
    have items := w.items.callee w.frame (k := 176) (d := 0) (top := 568) (by dsimp only; omega)
      (show 568 ≤ 176 + 392 by decide)
    have span := f.used.area.1
    rw [show (StackArea.callee ⟨base old, depth, 392⟩ 176 0 568).sp = dispatchBase old from
      dispatch_below.symm] at span
    refine read (size := 568) span (by omega) fun i lo' hi' => ?_
    have safe : H.Safe (dispatchBase old) m (dispatchBase old + word i) := by
      have := f.used.area.2 i (by dsimp only [StackArea.callee]; omega)
      rwa [show (StackArea.callee ⟨base old, depth, 392⟩ 176 0 568).sp = dispatchBase old from
        dispatch_below.symm] at this
    refine rest _ safe ?_ ?_ ?_
    · have := (base old).isLt
      have top := w.frame.held.write.1
      dsimp only at top
      rw [StackArea.below_nat (by omega)] at top
      rw [above, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    · have h := (own.frame f (off := i) (l := 1) (by dsimp only [StackArea.callee]; omega)).flip
      rw [show (StackArea.callee ⟨base old, depth, 392⟩ 176 0 568).sp = dispatchBase old from
        dispatch_below.symm] at h
      exact length_apart h
    · have h := (items.frame f (off := i) (l := 1) (by dsimp only [StackArea.callee]; omega)).flip
      rw [show (StackArea.callee ⟨base old, depth, 392⟩ 176 0 568).sp = dispatchBase old from
        dispatch_below.symm] at h
      exact item h
  have eq : StackPush.slot main i + off = main + word (24 * i + off.toNat) := by
    simp only [StackPush.slot, word, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.add_assoc]
  rw [eq]
  refine read (size := 24 * 1003) w.items.read.1 (by omega) fun j lo' hi' => ?_
  refine rest _ ((w.items.safe.2 j (by omega)).deeper least) (far _
    (w.frame.held.off_low (w.items.off.2 j (by omega)) (k := 176 + reach) (n := reach + 48) deep
      (by dsimp only; omega))) ?_ ?_
  · exact length_apart (apart.flip.field j 1 (by omega))
  · intro k above lt
    rw [StackPush.slot, ← BitVec.sub_sub, BitVec.add_comm main, BitVec.add_sub_cancel, word,
      BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (a := 24 * k) (by omega), Nat.mod_eq_of_lt (a := j) (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega

/-- After a nil return of a handler to the dispatcher, the opcode is done. The
handler may have changed the slots from `e` on. -/
theorem handlerAdvanceBelow (w : World p H I m old g vm pair main depth)
    (deep : 176 + reach ≤ depth)
    (script : ParseInput p I m old g data cap bytes)
    (at_ : HandlerFrame p (Wide H I old) m old vm main ra g data index bytes pos
      cap.toNat d ordinal count step h)
    (lt : e ≤ 1003) (apart : DisjointRead main (24 * 1003) vm 440)
    (leave : ∀ {r : Nat → Word} {heap : Memory}, t = ⟨t.pc, r, heap⟩ →
      Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode heap →
      r 2 = dispatchBase old →
      readLE heap (dispatchBase old) 8 = btcdRV64ExecuteOpcodeBase + 690 →
      DataAccess p.readable (dispatchBase old) 8 →
      RunToRet (some p) ⟨t.pc, r, heap⟩ (fun u =>
        u.pc = btcdRV64ExecuteOpcodeBase + 690 ∧ u.regs 2 = dispatchBase old + 104 ∧
        u.regs 27 = r 27 ∧ u.mem = heap ∧ u.regs 10 = r 10 ∧ u.regs 11 = r 11))
    (top : t.regs 2 = dispatchBase old) (thread : t.regs 27 = g)
    (nil : t.regs 10 = 0 ∧ t.regs 11 = 0) (kept : ∀ x, I x → t.mem x = h.mem x)
    (grown : H.Grown cost h.mem t.mem)
    (link : readLE t.mem (dispatchBase old) 8 = readLE h.mem (dispatchBase old) 8)
    (rest : ∀ x, H.Safe (dispatchBase old) h.mem x →
      reach + 48 ≤ (x - (dispatchBase old - word reach)).toNat → 8 ≤ (x - (vm + 296)).toNat →
      (∀ j, e ≤ j → j < 1003 → 24 ≤ (x - StackPush.slot main j).toNat) → t.mem x = h.mem x)
    (header : SliceAt t.mem (vm + 288) main (word same) 1003) :
    CheckedArrives p t (fun u => u.mem = t.mem ∧
      Advanced p H I m step.mem old g vm pair main ra data index bytes depth (pos + 1) cap.toNat
        same ordinal (count + 1) cost e u) := by
  obtain ⟨frame1, grown1, w1⟩ := w.stepped at_.kept script
  obtain ⟨callers, fields, slots⟩ := callersKeptBelow w1 deep lt apart kept link rest
  have kept1 : Preserved (Around I old) old 296 m h.mem := fun b n span away =>
    at_.kept b n (span.mono fun _ => .inl) away
  have back : HandlerFrame p (Around I old) m old vm main ra g data index bytes pos cap.toNat
      d ordinal count
      step h := { at_ with kept := kept1 }
  obtain ⟨u, path, same, after⟩ := back.returned leave top thread nil callers.around header
    w.env.setup
    w.env.parser (script.rebase (fun _ _ => rfl) fun _ => .inl) w.env.code w.env.dispatch
    w.env.frame
  have frame2 := w1.frame.lifted grown kept
  have script1 : ParseInput p I h.mem old g data cap bytes := script.rebase frame1.same fun _ => id
  refine ⟨u, path, same, after.rebase, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [same]
    exact w1.after frame2 grown script1
  · rw [same]
    exact frame1.lifted grown kept
  · rw [same]
    simpa using grown1.trans grown
  · intro off k fits a b c
    rw [same]
    exact (fields off k fits b).trans (at_.engine off k fits a b c)
  · rw [same]
    refine Eq.trans ?_ at_.saved
    have := callers.2.1 424 8 (by decide) (by decide)
    rwa [show dispatchBase old + word 424 = base old + 248 by
      rw [dispatch_below]
      generalize base old = y
      simp only [word]
      bv_omega] at this
  · intro i hi off fits
    rw [same]
    exact (slots i hi off fits).trans (at_.previous i (by omega) off fits)

/-- After a nil return of a handler to the dispatcher, the opcode is done. The
handler may have changed the slot `e` only. -/
theorem handlerAdvance (w : World p H I m old g vm pair main depth) (deep : 176 + reach ≤ depth)
    (script : ParseInput p I m old g data cap bytes)
    (at_ : HandlerFrame p (Wide H I old) m old vm main ra g data index bytes pos
      cap.toNat d ordinal count step h)
    (lt : e < 1003) (apart : DisjointRead main (24 * 1003) vm 440)
    (leave : ∀ {r : Nat → Word} {heap : Memory}, t = ⟨t.pc, r, heap⟩ →
      Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode heap →
      r 2 = dispatchBase old →
      readLE heap (dispatchBase old) 8 = btcdRV64ExecuteOpcodeBase + 690 →
      DataAccess p.readable (dispatchBase old) 8 →
      RunToRet (some p) ⟨t.pc, r, heap⟩ (fun u =>
        u.pc = btcdRV64ExecuteOpcodeBase + 690 ∧ u.regs 2 = dispatchBase old + 104 ∧
        u.regs 27 = r 27 ∧ u.mem = heap ∧ u.regs 10 = r 10 ∧ u.regs 11 = r 11))
    (top : t.regs 2 = dispatchBase old) (thread : t.regs 27 = g)
    (nil : t.regs 10 = 0 ∧ t.regs 11 = 0) (kept : ∀ x, I x → t.mem x = h.mem x)
    (grown : H.Grown cost h.mem t.mem)
    (link : readLE t.mem (dispatchBase old) 8 = readLE h.mem (dispatchBase old) 8)
    (rest : ∀ x, H.Safe (dispatchBase old) h.mem x →
      reach + 48 ≤ (x - (dispatchBase old - word reach)).toNat → 8 ≤ (x - (vm + 296)).toNat →
      24 ≤ (x - StackPush.slot main e).toNat → t.mem x = h.mem x)
    (header : SliceAt t.mem (vm + 288) main (word same) 1003) :
    CheckedArrives p t (fun u => u.mem = t.mem ∧
      Advanced p H I m step.mem old g vm pair main ra data index bytes depth (pos + 1) cap.toNat
        same ordinal (count + 1) cost e u) :=
  handlerAdvanceBelow w deep script at_ lt.le apart leave top thread nil kept grown link
    (fun x safe a b c => rest x safe a b (c e le_rfl lt)) header

end BtcLean.Impl.ISA.RV64.ScriptHash
