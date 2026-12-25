import BtcLean.Impl.ISA.X86.EngineVerdict
import BtcLean.Impl.ISA.X86.ModelGuarded
import BtcLean.Impl.ISA.X86.ModelPush

/-!
  # The example memory and the caller of btcd's NewEngine on x86-64

  Checked claims: the memory of the example meets every premise about the caller
  of NewEngine and Execute, for any two scripts that fit. In this memory the four
  objects of NewEngine have known addresses, and the caches of the runtime are
  valid when NewEngine returns.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.NewEngine (roots withObject)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop (Arrival)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.OpCheckSig (Lasting)
open BtcLean.Script (SpendContext isPayToScriptHash)

variable {body : TxBody} {i n depth : Nat} {input : TxIn} {sig pk : List UInt8}
  {flags : Script.Flags} {a x vm pair main alt script len size fs : Word} {m : Memory}
  {hash : Bool} {f : Flags} {r : Nat → Word} {s t : State} {ctx : SpendContext}
  {g : Option ProgramWords} {alive I : Word → Prop}

/-- The addresses of the four objects when NewEngine returns. A witness program inside
P2SH takes at most 11 more words of the arena. The caches are valid. -/
theorem built_place (used : arena.used m = 0)
    (back : Built hash permissions alive respond old fs vm pair main alt r f m script len size t g)
    (idle : ∀ x, alive x → Busy 0 x := by exact fun _ => busy_live) :
    (vm = spot 0 ∧ pair = spot 55 ∧ main = spot 61 ∧ alt = spot 3070) ∧
      (6070 ≤ arena.used t.mem ∧ arena.used t.mem ≤ 6081) ∧
        writerAssert.Cached permissions arena.heap t.mem := by
  obtain ⟨mid, before, via, rest, -, last, -⟩ := back
  obtain ⟨place, final, cached⟩ := stacks_place used via idle
  have same := frozen_used (.single last)
  refine ⟨place, ?_⟩
  rw [same]
  rcases rest with rfl | ⟨_, _, _, _, _, few, push⟩
  · exact ⟨by omega, cached_frozen (.single last) cached⟩
  obtain ⟨count, cached⟩ := push_place push final (by decide) few
  exact ⟨count, cached_frozen (.single last) cached⟩

/-- A byte below the arena or above the stack that is no record of the allocator. -/
def Idle (x : Word) : Prop :=
  (x.toNat < 0x4000000 ∨ 0x700000000000 ≤ x.toNat) ∧ ¬arena.Record x

/-- What NewEngine keeps lies below the arena. -/
theorem lasting_idle (h : Lasting live old x) : Idle x := (lasting_low h).imp_left .inl

/-- The stack area and the goroutine when NewEngine returns. The inputs are all
bytes that NewEngine keeps, and perhaps more. -/
theorem kept_frame (idle : ∀ x, I x → Idle x) (more : ∀ x, Lasting live old x → I x)
    (small : depth ≤ 2 ^ 40) (used : 6070 ≤ arena.used m)
    (guard : readLE m (thread + 16) 8 = 0) :
    GoFrame permissions arena.heap (seat depth) thread I m m where
  held := seat_held small
  aligned := (by decide : (old + 144).toNat % 8 = 0)
  used := by
    refine ⟨interval (show (old + 144).toNat + 152 ≤ 2 ^ 64 by decide) fun x lo hi =>
      seat_safe used (fun mine => ?_) (.inr lo), fun x lo _ => .inr ?_⟩
    · have := records mine
      have high : 0x600000000090 ≤ x.toNat := lo
      omega
    change 2 ^ 46 ≤ x.toNat at lo
    change 0x4000000 + 8 * 2 ^ 42 ≤ x.toNat
    omega
  guard := ⟨by decide, interval (by decide) fun x _ hi =>
      hi.trans (show (thread + 16).toNat + 8 < 2 ^ 47 by decide), guard_held.mono more⟩
  bound := by
    rw [guard]
    change 0 + depth ≤ (old + 144).toNat
    rw [show (old + 144).toNat = 0x600000000090 from by decide]
    omega
  off x mem := seat_off small (by have := (idle x mem).1; omega)
  same _ _ := rfl
  safe x mem := seat_safe used (idle x mem).2 (by have := (idle x mem).1; omega)

/-- An object of NewEngine holds none of these inputs. -/
theorem kept_owned (idle : ∀ x, I x → Idle x) (small : depth ≤ 2 ^ 40)
    (used : 6070 ≤ arena.used m) (low : 0x4000000 ≤ a.toNat)
    (high : a.toNat + n ≤ 0x4000000 + 8 * 6070) :
    GoOwned permissions arena.heap (seat depth) I a n m where
  read := interval (by omega) fun x _ up => show x.toNat < 2 ^ 47 by omega
  write := interval (by omega) fun x down up =>
    ⟨show 0x4000000 ≤ x.toNat by omega, show x.toNat < 2 ^ 47 by omega⟩
  safe := interval (by omega) fun x down up => seat_safe used (fun mine => by
    have := records mine
    omega) (.inl (by omega))
  off := interval (by omega) fun x _ up => seat_off small (.inl (by omega))
  apart x mine := by
    have := (idle x mine).1
    rw [BitVec.toNat_sub]
    omega

/-- When NewEngine returns, the loop of the example owns what it needs. -/
theorem kept_arrival (idle : ∀ x, I x → Idle x) (more : ∀ x, Lasting live old x → I x)
    (small : depth ≤ 2 ^ 40) (used : 6070 ≤ arena.used m)
    (guard : readLE m (thread + 16) 8 = 0) :
    Arrival permissions heap (seat depth) thread I (spot 0) (spot 55) (spot 61) (spot 3070) m where
  frame := (kept_frame idle more small used guard).guarded
  engine := (kept_owned idle small used (by decide) (by decide)).guarded
  list := (kept_owned idle small used (by decide) (by decide)).guarded
  items := (kept_owned idle small used (by decide) (by decide)).guarded
  others := (kept_owned idle small used (by decide) (by decide)).guarded

/-- No word of the arena is in use at the start. -/
theorem start_used (l : Fits body i input sig pk) :
    arena.used (start body i input sig pk) = 0 := by
  rw [GoBump.used, show arena.slot = counter from rfl,
    word_loaded l (v := 0) (field_mem (by simp [fields]))]
  exact Nat.min_eq_right (Nat.zero_le _)

private theorem script_kept (fits : a.toNat + n ≤ 0xf9bc40) : Span (Lasting live old) a n :=
  (Low.held (.inl fits)).mono fun _ h => h.2

/-- The first byte of the record of an opcode. -/
theorem opcode_first (op : UInt8) :
    Low (Tokenizer.record btcdAMD64OpcodesBase op) 1 := by
  have small := op.toBitVec.isLt
  have pos : (Tokenizer.record btcdAMD64OpcodesBase op).toNat =
      btcdAMD64OpcodesBase.toNat + op.toBitVec.toNat * 32 := by
    have base : btcdAMD64OpcodesBase.toNat < 2 ^ 32 := by decide
    simp only [Tokenizer.record, BitVec.toNat_add, BitVec.toNat_mul, BitVec.truncate_eq_setWidth,
      BitVec.toNat_setWidth, BitVec.reduceToNat]
    omega
  have below : 0xf9c028 ≤ btcdAMD64OpcodesBase.toNat ∧
    btcdAMD64OpcodesBase.toNat + 256 * 32 ≤ 0xfe0000 := by decide
  unfold Low
  rw [pos]
  omega

/-- The memory of the example meets every premise about the caller. -/
theorem engine_caller (l : Fits ctx.tx.body i input sig pk) (index : ctx.index = i)
    (left : Spend.Parses sig) (right : Spend.Parses pk)
    (paired : flags.witness = true → flags.p2sh = true)
    (empty : flags.witness = true → ctx.tx.inputWitness i = []) (small : depth ≤ 2 ^ 40)
    (room : n ≤ 8 * (2 ^ 42 - 6081)) :
    EngineCaller permissions live (Lasting live old) respond heap (seat depth) n
      (start ctx.tx.body i input sig pk) (registers flags i pk) f old 0 0x400000 (pk := pk)
      (entry l) flags ctx := by
  have c := caller (f := f) l left right paired
  obtain ⟨spans, sized, aligned, text⟩ := posted l
  have used := start_used l
  have image {base : Word} {text : Array (BitVec 8)} (mem : (base, text) ∈ code) :
      RV64.NewEngine.Loaded live old (start ctx.tx.body i input sig pk) base text
        (UserSpan permissions.executable base text.size) := coded l mem
  exact {
    top := c.top
    zero := c.zero
    link := c.link
    mask := c.mask
    nocache := rfl
    size := c.size
    unlocking := c.unlocking
    locking := c.locking
    short := ⟨l.sigSmall, l.pkSmall⟩
    source := c.source
    witness := fun on => by
      rw [empty on]
      exact ⟨paired on, entry_witness l, image (by simp [code, engine]),
        image (by simp [code, engine]), image (by simp [code, engine]),
        image (by simp [code, engine]), image (by simp [code, engine])⟩
    setup := c.setup
    parser := c.parser
    scanner := ⟨image (by simp [code, engine]),
      fun op => Low.read (opcode_first op)⟩
    stack := c.stack
    free := c.free
    objects := c.objects
    engine := fun vm t via => by
      obtain ⟨rfl, -⟩ := object_place via used (by decide) (fun _ => busy_live) (by decide)
      exact object_clear (by decide)
    array := fun vm pair t via => (c.apart vm pair t via).2
    allocations := c.allocations
    inputs := fun _ mem => mem
    scripts := ⟨script_kept (by have := l.sigSmall; change 0xc000 + _ ≤ _; omega),
      script_kept (by have := l.pkSmall; change 0x9000 + _ ≤ _; omega)⟩
    spans := spans
    lined := aligned
    sized := sized
    body := ⟨text.symm, index.symm⟩
    area := ⟨rfl, (by decide : 64 ≤ 152)⟩
    later := fun vm pair main alt s _ ret => by
      obtain ⟨⟨rfl, rfl, rfl, rfl⟩, count, cached⟩ := built_place used ret
      refine ⟨kept_arrival (fun _ => lasting_idle) (fun _ => id) small count.1
        ((ret.data.kept _ _ ⟨guard_held.1, fun j lt => (guard_held.2 j lt).1⟩ fun j lt =>
          (guard_held.2 j lt).2).trans (word_loaded l (field_mem (by simp [fields])))), ?_⟩
      rw [heap, GoHeap.guarded_room cached]
      change n ≤ 8 * (2 ^ 42 - arena.used s.mem)
      have := count.2
      omega }

end BtcLean.Impl.ISA.X86.Model
