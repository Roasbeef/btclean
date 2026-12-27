import BtcLean.Impl.ISA.RV64.EngineCaller

/-!
  # The state in which NewEngine leaves the caller on RV64

  Execute reads the engine, the list of the two scripts and the inputs of the
  caller. It does not read the frame of NewEngine. The caller can pass a pointer
  to the cached hashes, or NewEngine can compute them.

  Checked claims:
  * The return of NewEngine with the hashes of its caller gives such a state.
  * The fields of the engine come from the arguments of the constructor, except
    for the pointer to the hashes, which can be any pointer.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)

/-- The registers of a caller that passes the hashes at `x`. -/
def hashed (r : Nat → Word) (x : Word) : Nat → Word := fun k => if k = 17 then x else r k

/-- With the argument itself nothing changes. -/
theorem hashed_self (r : Nat → Word) : hashed r (r 17) = r := by
  funext k
  unfold hashed
  split
  · next eq => rw [eq]
  · rfl

/-- NewEngine has returned the engine `vm` and a nil error. The registers `r` and the memory `m`
are from its call, and `I` holds the inputs of the caller. The engine points to the hashes at `x`,
and it holds the words `g` of a witness program. -/
structure Rested (hash : Bool) (g : Fin 4 → Word) (I : Word → Prop) (vm pair main alt : Word)
    (r : Nat → Word) (x : Word) (m : Memory) (script len cap : Word) (s : State) : Prop where
  /-- The caller continues after its call. -/
  back : s.pc = r 1 ∧ s.regs 2 = r 2 ∧ s.regs 27 = r 27
  /-- The result is the engine. -/
  self : s.regs 10 = vm
  /-- The error is nil. -/
  success : s.regs 11 = 0 ∧ s.regs 12 = 0
  /-- The four objects of the engine do not overlap. -/
  separate : Separate vm pair main alt
  /-- They are aligned. -/
  lined : vm.toNat % 8 = 0 ∧ pair.toNat % 8 = 0 ∧ main.toNat % 8 = 0 ∧ alt.toNat % 8 = 0
  /-- The fields of the engine. -/
  fields : Fields m (hashed r x) vm pair script len cap main alt hash g s.mem
  /-- The first script in the list. -/
  unlocking : SliceAt s.mem pair script len cap
  /-- The second script. -/
  locking : SliceAt s.mem (pair + 24) (r 10) (r 11) (r 12)
  /-- The inputs keep their values. -/
  same : ∀ y, I y → s.mem y = m y

variable {p : Permissions} {live I : Word → Prop} {respond : State → Option State}
  {rest : State → State → Prop} {S V E : Service} {H : GoHeap} {a : StackArea}
  {room i count : Nat} {m : Memory} {r : Nat → Word}
  {old vm pair main alt script len cap x : Word} {sig pk : List UInt8}
  {flags : Script.Flags} {ctx : SpendContext} {s : State} {hash : Bool} {g : Fin 4 → Word}
  {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count sig.length}

namespace Built

/-- The memory after the return. -/
theorem data (h : Built hash g rest p live respond old vm pair main alt r m script len cap s) :
    ∃ model, FrameData p live old vm pair m r script len cap model s.mem := by
  obtain ⟨-, -, model, -, -, -, -, ⟨-, -, -, -, -, -, -, -, -, data⟩, -⟩ := h
  exact ⟨model, data⟩

/-- The fields of the engine. -/
theorem fields (h : Built hash g rest p live respond old vm pair main alt r m script len cap s) :
    Fields m r vm pair script len cap main alt hash g s.mem := by
  obtain ⟨-, -, -, -, -, -, -, -, fields⟩ := h
  exact fields

/-- The registers after the return. -/
theorem registers
    (h : Built hash g rest p live respond old vm pair main alt r m script len cap s) :
    s.pc = r 1 ∧ s.regs 2 = r 2 ∧ s.regs 27 = r 27 ∧ s.regs 10 = vm ∧ s.regs 11 = 0 ∧
      s.regs 12 = 0 := by
  obtain ⟨-, -, -, -, -, -, -, ⟨pc, sp, tls, self, -, tab, obj, -⟩, -⟩ := h
  exact ⟨pc, sp, tls, self, tab, obj⟩

/-- The four objects are aligned. -/
theorem lined (h : Built hash g rest p live respond old vm pair main alt r m script len cap s) :
    vm.toNat % 8 = 0 ∧ pair.toNat % 8 = 0 ∧ main.toNat % 8 = 0 ∧ alt.toNat % 8 = 0 := by
  obtain ⟨-, -, _, -, -, -, -, ⟨-, -, -, -, -, -, -, items, others, held⟩, -⟩ := h
  exact ⟨held.engine.2.2.1, held.array.2.2.1, items.2.2.1, others.2.2.1⟩

end Built

/-- The four objects do not overlap. -/
theorem objects_separate {model heap : Memory}
    (held : FrameData p live old vm pair m r script len cap model heap)
    (items : Allocated p (roots live vm pair) old main (24 * 1003))
    (others : Allocated p (withObject (roots live vm pair) main (24 * 1003)) old alt (24 * 1000)) :
    Separate vm pair main alt := by
  have one : Span (roots live vm pair) vm 440 := held.engine.protectedSpan.mono fun _ => .inl
  have two : Span (roots live vm pair) pair 48 := held.array.protectedSpan
  have three : Span (withObject (roots live vm pair) main (24 * 1003)) main (24 * 1003) :=
    items.protectedSpan
  simp only [Separate, List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.not_mem_nil,
    or_false, forall_eq, List.Pairwise.nil, and_true, false_imp_iff, implies_true]
  exact ⟨⟨(Apart.of_reads (held.array.apart held.engine.protectedSpan)).symm,
      (Apart.of_reads (items.apart one)).symm,
      (Apart.of_reads (others.apart (one.mono fun _ => .inl))).symm⟩,
    ⟨(Apart.of_reads (items.apart two)).symm,
      (Apart.of_reads (others.apart (two.mono fun _ => .inl))).symm⟩,
    (Apart.of_reads (others.apart three)).symm⟩

namespace EngineCaller

variable (h : EngineCaller p live I respond rest S V E H a room m r old (pk := pk) at_ flags ctx)
include h

/-- The inputs keep their values while the frame of NewEngine and its new objects change. -/
theorem keeps {model heap : Memory}
    (data : FrameData p live old vm pair m r script len cap model heap) (x : Word) (mem : I x) :
    heap x = m x := by
  obtain ⟨alive, away⟩ := h.inputs x mem
  have one : ∀ j, j < 1 → x + BitVec.ofNat 64 j = x := fun j lt => by
    obtain rfl : j = 0 := by omega
    exact BitVec.add_zero x
  have read := data.kept x 1 ⟨by have := x.isLt; omega, fun j lt => (one j lt).symm ▸ alive⟩
    fun j lt => (one j lt).symm ▸ away
  have read : (heap x).setWidth 64 = (m x).setWidth 64 := by simpa [readLE] using read
  simpa using congrArg (BitVec.setWidth 8) read

/-- NewEngine leaves this state if the caller passes the hashes. -/
theorem rested (ret : Built hash g rest p live respond old vm pair main alt r m script len cap s) :
    Rested hash g I vm pair main alt r (r 17) m script len cap s := by
  obtain ⟨pc, top, thread, self, r11, r12⟩ := ret.registers
  have lined := ret.lined
  have fields := ret.fields
  obtain ⟨-, -, _, -, -, -, -, ⟨-, -, -, -, -, -, -, items, others, data⟩, -⟩ := ret
  exact ⟨⟨pc, top, thread⟩, self, ⟨r11, r12⟩, objects_separate data items others, lined,
    (hashed_self r).symm ▸ fields, data.unlocking, data.locking, h.keeps data⟩

end EngineCaller

/-- The registers after the return. -/
theorem Rested.registers (h : Rested hash g I vm pair main alt r x m script len cap s) :
    s.pc = r 1 ∧ s.regs 2 = r 2 ∧ s.regs 27 = r 27 ∧ s.regs 10 = vm ∧ s.regs 11 = 0 ∧
      s.regs 12 = 0 :=
  ⟨h.back.1, h.back.2.1, h.back.2.2, h.self, h.success⟩

/-- The signature cache, the hashes and the amount of the spent output. -/
theorem Rested.caches (h : Rested hash g I vm pair main alt r x m script len cap s) :
    readLE s.mem (vm + 88) 8 = r 16 ∧ readLE s.mem (vm + 96) 8 = x ∧
      readLE s.mem (vm + 416) 8 = r 8 := h.fields.caches

/-- The flags of the Script rules. -/
theorem Rested.flagged (h : Rested hash g I vm pair main alt r x m script len cap s) :
    readLE s.mem vm 4 = ((r 15).truncate 32).zeroExtend 64 :=
  (congrArg (readLE s.mem · 4) (BitVec.add_zero vm)).symm.trans h.fields.flags

/-- The tokenizer is at the start of the first script that is not empty. -/
theorem Rested.fresh (h : Rested hash g I vm pair main alt r x m script len cap s) :
    Scan.Fresh s.mem (vm + 176) (if len = 0 then r 10 else script)
      (if len = 0 then r 11 else len) (if len = 0 then r 12 else cap) := h.fields.fresh

end BtcLean.Impl.ISA.RV64.NewEngine
