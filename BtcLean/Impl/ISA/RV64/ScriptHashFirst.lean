import BtcLean.Impl.ISA.RV64.ExecuteFrame
import BtcLean.Impl.ISA.RV64.ExecuteReadInitial
import BtcLean.Impl.ISA.RV64.ExecuteWorldMoves
import BtcLean.Impl.ISA.RV64.ExecutePushReady

/-!
  # The first step of Execute on RV64

  The proof uses the fields of the engine and not the whole model of the
  constructor, so it also covers an engine with the P2SH mark.

  Checked claims:
  * Execute calls Step for the first opcode of the script at any index.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {m : Memory}
  {old g vm pair main ra data cap index : Word} {bytes : List UInt8} {depth : Nat} {t : State}

/-- From the entry of Execute on an engine that has not run an opcode of its script. -/
theorem firstRun (w : World p H I m old g vm pair main depth)
    (script : ParseInput p I m old g data cap bytes)
    (fields : PushFields m vm index) (header : SliceAt m (vm + 288) main (word 0) 1003)
    (version : readLE m (vm + 80) 2 = 0) (callback : readLE m (vm + 432) 8 = 0)
    (fresh : Scan.Fresh m (vm + 176) data (word bytes.length) cap)
    (counters : readLE m (vm + 160) 8 = 0 ∧ readLE m (vm + 376) 8 = 0)
    (pc : t.pc = btcdRV64ExecuteBase) (link : t.regs 1 = ra) (top : t.regs 2 = old + 200)
    (thread : t.regs 27 = g) (ptr : t.regs 10 = vm) (mem : t.mem = m) :
    CheckedArrives p t (fun u => u.mem = saved m (base old) vm ra ∧
      PushReady (fun x => I x ∨ H.records x) m old vm main ra g data index bytes 0 cap.toNat 0 0 0
        u) := by
  obtain ⟨_, r, _⟩ := t
  dsimp only at pc link top thread ptr mem
  have mem := mem.symm
  subst pc mem
  have env := w.wide script
  have script1 : ParseInput p (fun x => I x ∨ H.records x) m old g data cap bytes :=
    { script with backing := script.backing.mono fun _ => .inl }
  have layout := ReadLayout.ofParser env.setup env.images env.parser script1 env.held.engine
    env.clear env.free
  have wrapper := reuse env.free env.images.wrapper
  have loop := reuse env.free env.images.loop
  have low := w.frame.held.deep
  have deep := w.deep
  have guarded := w.frame.bound
  dsimp only at low guarded
  have fit := layout.write.1
  have room : (readLE m (g + 16) 8).toNat < (base old).toNat := by omega
  have high (k : Word) (lt : k.toNat < 296) :
      (readLE m (g + 16) 8).toNat < (base old + k).toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega
  have full : (readLE m (g + 16) 8).toNat < (base old + 296).toNat := by
    have span := w.frame.held.write.1
    dsimp only at span
    rw [StackArea.below_nat (by omega)] at span
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by
      change (base old).toNat + 296 < 2 ^ 64
      omega)]
    change _ < (base old).toNat + 296
    omega
  obtain ⟨⟨pc, a, out⟩, run, at_, link1, top1, ptr1, g1, same⟩ :=
    enter wrapper.1 wrapper.2.1 wrapper.2.2.2 layout.write layout.aligned layout.engine
      layout.align layout.apart version callback (top.trans (caller old).symm) ptr
      (by rw [thread]; exact layout.guard) (by rw [thread]; exact full)
  dsimp only at at_ link1 top1 ptr1 g1 same
  subst pc out
  have g2 : a 27 = g := g1.trans thread
  obtain ⟨u, more, at_, link2, top2, ptr2, g3, same⟩ :=
    firstStep (loop.1.afterStore 8 (r 1) (loop.2.2.2.storeField 280 8 (by decide))) loop.2.1
      loop.2.2.2 layout.write layout.aligned (by rw [g2]; exact layout.guard)
      (by rw [g2]; exact layout.guardAway) (by rw [g2]; exact high 280 (by decide)) link1 top1 ptr1
  rw [link] at same
  have frame := saved_framed m (base old) vm ra
  have field (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440) :
      readLE u.mem (vm + off) n = readLE m (vm + off) n := by
    rw [same]
    exact frame _ _ (by simpa using layout.apart.field off.toNat n fits)
  obtain ⟨-, -, -, -, prev, -, -⟩ := id fresh
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at prev
  obtain ⟨slot280, slot256, slot288⟩ := saved_slots m (base old) vm ra
  refine ⟨u, run.trans more, same, at_, link2, top2, ptr2, g3.trans g2, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · simp (disch := decide) only [PushFields, field]
    exact fields
  · rw [same]
    exact ⟨slot256, slot280, slot288⟩
  · simp (disch := decide) only [SliceAt, BitVec.add_assoc, field]
    simpa only [SliceAt, BitVec.add_assoc] using header
  · rw [same]
    rw [show cap = word cap.toNat by simp [word]] at fresh
    have fresh1 : Scan.Fresh (saved m (base old) vm ra) (vm + 176) data (word bytes.length)
        (word cap.toNat) := by
      rw [same] at field
      simp (disch := decide) only [Scan.Fresh, BitVec.add_assoc, BitVec.ofNat_eq_ofNat,
        BitVec.reduceAdd, field] at fresh ⊢
      exact fresh
    exact fresh1.input (sp := base old) (size := 296) frame layout.tables layout.flag
      env.setup.disabled script.contents env.parser.tables
  · exact (congrArg (·.truncate 32) (field 208 4 (by decide))).trans (prev.trans rfl)
  · rw [field _ _ (by decide), counters.1]
    rfl
  · rw [field _ _ (by decide), counters.2]
    rfl
  · rw [same]
    intro x k span away
    exact frame _ _ (separate (env.free x k span away)).1

end BtcLean.Impl.ISA.RV64.ScriptHash
