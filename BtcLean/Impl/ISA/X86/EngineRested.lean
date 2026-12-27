import BtcLean.Impl.ISA.X86.EngineBase
import BtcLean.Impl.ISA.X86.EngineBuilt
import BtcLean.Impl.ISA.X86.LoopArrival

/-!
  # The state in which NewEngine leaves the caller on x86-64

  Execute reads the engine, the list of the two scripts and the inputs of the
  caller. It does not read the frame of NewEngine. The caller can pass a pointer
  to the cached hashes, or NewEngine can compute them.

  Checked claims:
  * The return of NewEngine with the hashes of its caller gives such a state.
  * The fields of the engine come from the arguments of the constructor, except
    for the pointer to the hashes, which can be any pointer.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (EngineBytes SliceAt roots withObject)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop (Separate)
open BtcLean.Script (SpendContext)

/-- The registers of a caller that passes the hashes at `x`. -/
def hashed (r : Nat → Word) (x : Word) : Nat → Word := fun k => if k = 10 then x else r k

/-- With the argument itself nothing changes. -/
theorem hashed_self (r : Nat → Word) : hashed r (r 10) = r := by
  funext k
  unfold hashed
  split
  · next eq => rw [eq]
  · rfl

/-- NewEngine has returned the engine `vm` and a nil error. The registers `r` and the memory `m`
are from its call, and `I` holds the inputs of the caller. The engine points to the hashes at `x`,
to the witness program `g` and to the table `o` of the spent outputs. -/
structure Rested (hash : Bool) (I : Word → Prop) (vm pair main alt : Word) (r : Nat → Word)
    (x : Word) (m : Memory) (script len cap : Word) (s : State) (g : Option ProgramWords)
    (o : Word × Word) : Prop where
  /-- The caller continues after its call. -/
  back : s.pc = readLE m (r 4) 8
  /-- The return address is no longer on the stack. -/
  top : s.regs 4 = r 4 + 8
  /-- The goroutine. -/
  thread : s.regs 14 = r 14
  /-- The register that Go keeps at zero. -/
  zero : s.regs 46 = 0 ∧ s.regs 47 = 0
  /-- The result is the engine. -/
  self : s.regs 0 = vm
  /-- The error is nil. -/
  success : s.regs 3 = 0 ∧ s.regs 1 = 0
  /-- The four objects of the engine do not overlap. -/
  separate : Separate vm pair main alt
  /-- They are aligned. -/
  lined : vm.toNat % 8 = 0 ∧ pair.toNat % 8 = 0 ∧ main.toNat % 8 = 0 ∧ alt.toNat % 8 = 0
  /-- The bytes of the engine. -/
  bytes : BuiltBytes hash vm pair main alt (hashed r x) m script len cap g o s.mem
  /-- The first script in the list. -/
  unlocking : SliceAt s.mem pair script len cap
  /-- The second script. -/
  locking : SliceAt s.mem (pair + 24) (r 0) (r 3) (r 1)
  /-- The inputs keep their values. -/
  same : ∀ y, I y → s.mem y = m y

variable {p : Permissions} {live I : Word → Prop} {respond : State → Option State}
  {a : StackArea} {m : Memory} {r : Nat → Word} {f : Flags}
  {old fs ra vm pair main alt script len cap x : Word} {i count : Nat} {sig pk : List UInt8}
  {flags : Script.Flags} {ctx : SpendContext} {s : State} {hash : Bool} {g : Option ProgramWords}
  {o : Word × Word}
  {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count sig.length} {sc : Word}

/-- A live byte outside the frame of NewEngine keeps its value while NewEngine runs. -/
theorem preserved_byte {heap : Memory} {x : Word} (kept : Preserved live old 296 m heap)
    (alive : live x) (away : 296 ≤ (x - old).toNat) : heap x = m x := by
  have one : ∀ j, j < 1 → x + BitVec.ofNat 64 j = x := fun j lt => by
    obtain rfl : j = 0 := by omega
    exact BitVec.add_zero x
  have read := kept x 1 ⟨by have := x.isLt; omega, fun j lt => (one j lt).symm ▸ alive⟩
    fun j lt => (one j lt).symm ▸ away
  have read : (heap x).setWidth 64 = (m x).setWidth 64 := by simpa [readLE] using read
  simpa using congrArg (BitVec.setWidth 8) read

namespace EngineBase

/-- The inputs keep their values while NewEngine runs. -/
theorem same {heap : Memory}
    (h : EngineBase p live I respond a m r f old fs ra (pk := pk) at_ flags ctx sc)
    (kept : Preserved live old 296 m heap) (x : Word) (mem : I x) : heap x = m x :=
  preserved_byte kept (h.inputs x mem).1 (h.inputs x mem).2

/-- The four objects do not overlap. -/
theorem separate {model heap : Memory}
    (data : FrameData p live old vm pair m r script len cap model heap)
    (items : Allocated p (roots live vm pair) old main (24 * 1003))
    (others : Allocated p (withObject (roots live vm pair) main (24 * 1003)) old alt (24 * 1000)) :
    Separate vm pair main alt := by
  have one : Span (roots live vm pair) vm 440 := data.engine.protectedSpan.mono fun _ => .inl
  have two : Span (roots live vm pair) pair 48 := data.array.protectedSpan
  have three : Span (withObject (roots live vm pair) main (24 * 1003)) main (24 * 1003) :=
    items.protectedSpan
  simp only [Separate, List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.not_mem_nil,
    or_false, forall_eq, List.Pairwise.nil, and_true, false_imp_iff, implies_true]
  exact ⟨⟨(Apart.of_reads (data.array.apart data.engine.protectedSpan)).symm,
      (Apart.of_reads (items.apart one)).symm,
      (Apart.of_reads (others.apart (one.mono fun _ => .inl))).symm⟩,
    ⟨(Apart.of_reads (items.apart two)).symm,
      (Apart.of_reads (others.apart (two.mono fun _ => .inl))).symm⟩,
    (Apart.of_reads (others.apart three)).symm⟩

/-- NewEngine leaves this state if the caller passes the hashes. -/
theorem rested (h : EngineBase p live I respond a m r f old fs ra (pk := pk) at_ flags ctx sc)
    (ret : BuiltWith hash p live old fs vm pair main alt r m script len cap s g o) :
    Rested hash I vm pair main alt r (r 10) m script len cap s g o := by
  have ⟨pc, top, _, thread, _, low, high, self, _, r3, r1, items, others, data⟩ := ret
  exact ⟨pc, top, thread, ⟨low, high⟩, self, ⟨r3, r1⟩, separate data items others,
    ⟨data.engine.2.2.1, data.array.2.2.1, items.2.2.1, others.2.2.1⟩,
    (hashed_self r).symm ▸ data.bytes, data.unlocking, data.locking, h.same data.kept⟩

end EngineBase

namespace Rested

variable (h : Rested hash I vm pair main alt r x m script len cap s g o)
include h

/-- The zero fields. -/
theorem zeros :
    readLE s.mem (vm + 80) 2 = 0 ∧ readLE s.mem (vm + 168) 8 = 0 ∧
    readLE s.mem (vm + 312) 1 = 0 ∧ readLE s.mem (vm + 344) 1 = 0 ∧
    readLE s.mem (vm + 352) 8 = 0 ∧ readLE s.mem (vm + 360) 8 = 0 ∧
    readLE s.mem (vm + 368) 8 = 0 ∧ readLE s.mem (vm + 376) 8 = 0 ∧
    readLE s.mem (vm + 424) 8 = 0 ∧ readLE s.mem (vm + 432) 8 = 0 :=
  h.bytes.zeros

/-- The arguments of the constructor. -/
theorem arguments :
    readLE s.mem vm 4 = ((r 8).truncate 32).zeroExtend 64 ∧ readLE s.mem (vm + 72) 8 = r 6 ∧
    readLE s.mem (vm + 88) 8 = r 9 ∧
    ∀ k : Fin 8, readLE s.mem (vm + word (8 + 8 * k.val)) 8 =
      readLE m (r 7 + BitVec.ofNat 64 (8 * k.val)) 8 :=
  h.bytes.arguments

/-- The pointer to the hashes of the transaction, and the amount of the spent output. -/
theorem cached : readLE s.mem (vm + 96) 8 = x ∧ readLE s.mem (vm + 416) 8 = r 11 :=
  h.bytes.cached

/-- The tokenizer is at the start of the first script that is not empty. -/
theorem fresh : Scan.Fresh s.mem (vm + 176) (if len = 0 then r 0 else script)
    (if len = 0 then r 3 else len) (if len = 0 then r 1 else cap) :=
  h.bytes.fresh

/-- The list of scripts, the index of the first script that is not empty, and
the two empty stacks. -/
theorem headers :
    SliceAt s.mem (vm + 128) pair 2 2 ∧
    readLE s.mem (vm + 152) 8 = (if len = 0 then 1 else 0) ∧
    SliceAt s.mem (vm + 288) main 0 1003 ∧ SliceAt s.mem (vm + 320) alt 0 1000 :=
  h.bytes.headers

/-- The P2SH mark. -/
theorem marker : readLE s.mem (vm + 82) 1 = bif hash then 1 else 0 := h.bytes.marker

/-- The pointer of the witness program is zero if there is none. -/
theorem pointer : readLE s.mem (vm + 392) 8 = g.elim 0 ProgramWords.ptr := h.bytes.pointer

omit h in
/-- The words of the witness program. -/
theorem words {g : ProgramWords}
    (h : Rested hash I vm pair main alt r x m script len cap s (some g) o) :
    readLE s.mem (vm + 384) 8 = g.ver ∧ readLE s.mem (vm + 392) 8 = g.ptr ∧
    readLE s.mem (vm + 400) 8 = g.len ∧ readLE s.mem (vm + 408) 8 = g.cap :=
  h.bytes.words

omit h in
/-- The table of the spent outputs. -/
theorem outputs {g : ProgramWords}
    (h : Rested hash I vm pair main alt r x m script len cap s (some g) o) :
    readLE s.mem (vm + 104) 8 = o.1 ∧ readLE s.mem (vm + 112) 8 = o.2 ∧
    readLE s.mem (vm + 120) 8 = o.2 :=
  h.bytes.outputs

end Rested

end BtcLean.Impl.ISA.X86.NewEngine
