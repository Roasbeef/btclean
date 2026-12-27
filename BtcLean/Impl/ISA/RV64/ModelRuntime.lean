import BtcLean.Impl.ISA.RV64.EngineStacks
import BtcLean.Impl.ISA.RV64.ModelStack
import BtcLean.Impl.ISA.Spend.MalformedStorage

/-!
  # The example runtime inside NewEngine on RV64

  NewEngine asks the Go runtime for its objects and for the values of its errors. The model
  answers from the same bump allocator as in Execute. It puts the text and the value of an
  error into two areas of the arena behind the two stacks. The program cannot write the
  records of the allocator, so the counter stays the same between two calls.

  Checked claims:
  * Every allocation takes the next free words and leaves each address in use alone.
  * The program and the runtime keep the records valid.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (copyError destination)
open BtcLean.Impl.ISA.RV64.Runtime (plan ret)
open BtcLean.Impl.ISA.Spend.Malformed (target)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word Storage Keeps messageSize)

/-- The stack pointer inside NewEngine. The caller of NewEngine calls Execute from the same
stack pointer. -/
def root : Word := old + (-160)

/-- What the caller of NewEngine relies on: the memory below the arena without the records of
the allocator, two fields of the signature cache, the stack bound of the goroutine, and all
memory from the frame of NewEngine
on. -/
def live (x : Word) : Prop :=
  x.toNat < 0x4000000 ∧ ¬arena.Record x ∨
    0x70000000001000 ≤ x.toNat ∧ x.toNat < 0x70000000001010 ∨
      0x7ffffffffffff8 ≤ x.toNat ∧ x.toNat < 0x80000000000000 ∨ root.toNat ≤ x.toNat

/-- The place for the value of an error. It misses the 296 bytes from the stack pointer `sp`.
If these bytes are not near the two areas, it also misses the text at `text`. -/
def shelf (sp text : Word) : Word :=
  if sp.toNat + 296 ≤ 0x4050000 ∨ 0x4070000 ≤ sp.toNat then target text else destination sp

/-- The memory below the arena without the records of the allocator. No call of the
runtime may change it. -/
def Spared (x : Word) : Prop := x.toNat < 0x4000000 ∧ ¬arena.Record x

/-- The planned answer of the runtime to a call of NewEngine. An array grows to exactly
the length that the caller asks for. -/
def answer (s : State) : Option State :=
  if s.pc = btcdRV64ConcatString4Base then
    let parts := Next.strings s.regs
    some (ret s (EngineWitness.window 5) (word (messageSize parts)) 0
      (VerifyMessage.write s.mem (EngineWitness.window 5) parts))
  else if s.pc = btcdRV64ConvTBase then
    let dst := shelf (s.regs 2) (readLE s.mem (s.regs 11 + 8) 8)
    some (ret s dst 0 0 (copyError s.mem (s.regs 11) dst))
  else if s.pc = btcdRV64GrowSliceBase then
    some (ret s (arena.top s.mem) (s.regs 11) (s.regs 11)
      (arena.take s.mem (s.regs 11).toNat fun i => s.mem (s.regs 10 + word i)))
  else (plan arena s).map (·.2)

open Classical in
/-- The answer of the runtime to a call of NewEngine. There is none if it would damage the
code or the constants. -/
noncomputable def respond (s : State) : Option State :=
  (answer s).filter fun t => ∀ x, Spared x → t.mem x = s.mem x

variable {s t : State} {m : Memory} {n k : Nat} {x : Word} {protect : Word → Prop}

open Classical in
/-- An answer that spares the memory below the arena. -/
theorem respond_of {a b c : Word} (eq : answer s = some (ret s a b c m))
    (keep : Keeps Spared s.mem m) : respond s = some (ret s a b c m) :=
  Option.filter_eq_some_iff.mpr ⟨eq, decide_eq_true keep⟩

/-- Every answer spares this memory. -/
theorem respond_keeps (eq : respond s = some t) : Keeps Spared s.mem t.mem := by
  simpa only [decide_eq_true_eq, Keeps] using (Option.filter_eq_some_iff.mp eq).2

/-- The inputs of Execute are among the bytes that the caller relies on. -/
theorem given_live (h : given x) : live x := by
  rcases h with low | high
  · exact .inl ⟨low.1.2, low.2⟩
  have : root.toNat ≤ 0xe0000000000000 := by decide
  unfold live
  omega

/-- They lie outside the frame of NewEngine. -/
theorem given_outside (h : given x) : 296 ≤ (x - root).toNat := by
  have at_ : root.toNat = 0xbfffffffffff60 := by decide
  rw [BitVec.toNat_sub, at_]
  rcases h with low | high <;> omega

/-- The program cannot write a byte below the arena. -/
theorem frozen (run : CheckedTrace permissions s t) (low : x.toNat < 0x4000000) :
    t.mem x = s.mem x :=
  run.frame fun write => by
    change 0x4000000 ≤ x.toNat at write
    omega

/-- The counter depends only on bytes below the arena. -/
theorem used_same {out : Memory} (same : ∀ x : Word, x.toNat < 0x4000000 → out x = m x) :
    arena.used out = arena.used m := by
  have eq : readLE out arena.slot 8 = readLE m arena.slot 8 := by
    refine Spend.TxRead.Spans.keep (P := fun x => x.toNat < 0x4000000) same ?_
    exact interval (by decide) fun x _ hi => hi.trans (by decide)
  unfold GoBump.used
  rw [eq]

/-- The program cannot change the counter. -/
theorem frozen_used (run : CheckedTrace permissions s t) : arena.used t.mem = arena.used s.mem :=
  used_same fun _ => frozen run

/-- Valid records stay valid while the program runs. -/
theorem valid_frozen (run : CheckedTrace permissions s t) (h : arena.Valid s.mem) :
    arena.Valid t.mem :=
  h.same fun x mine => frozen run (by have := records mine; omega)

/-- The bytes in use when the counter is `k`, apart from the records. -/
def Busy (k : Nat) (x : Word) : Prop :=
  (x.toNat < 0x4000000 + 8 * k ∨ 0x4000000 + 8 * (7 * 2 ^ 49 - 2 ^ 23) + 0x1000 ≤ x.toNat) ∧
    ¬arena.Record x

/-- This memory is in use. -/
theorem spared_busy (h : Spared x) : Busy k x := ⟨.inl (by have := h.1; omega), h.2⟩

/-- The next object. -/
theorem fresh (used : arena.used m = k) (few : k + (n + 7) / 8 ≤ 7 * 2 ^ 49 - 2 ^ 23)
    (busy : ∀ x, protect x → Busy k x) (f : Nat → BitVec 8) :
    (arena.top m).toNat = 0x4000000 + 8 * k ∧ arena.used (arena.take m n f) = k + (n + 7) / 8 ∧
      Keeps protect m (arena.take m n f) ∧
      Storage protect permissions.readable (arena.top m) n ∧
      Span permissions.writable (arena.top m) n ∧
      (∀ i, i < n → arena.take m n f (arena.top m + word i) = f i) ∧
        arena.Valid (arena.take m n f) := by
  have room : arena.heap.charge n ≤ arena.heap.room m := by
    change 8 * ((n + 7) / 8) ≤ 8 * (7 * 2 ^ 49 - 2 ^ 23 - arena.used m)
    omega
  have top : (arena.top m).toNat = 0x4000000 + 8 * k := by
    change (word (0x4000000 + 8 * arena.used m)).toNat = _
    rw [used, word, BitVec.toNat_ofNat]
    omega
  obtain ⟨-, read, write, -, -, bytes, effect⟩ := arena.take_spec (p := permissions) (sp := 0)
    (rs := []) usable.1 usable.2.1 room f
  refine ⟨top, by rw [arena.take_used room, used], fun x mine => ?_, ⟨?_, read, ?_⟩,
    write, bytes, GoBump.valid_take (by change _ ≤ 7 * 2 ^ 49 - 2 ^ 23 - arena.used m; omega)⟩
  · obtain ⟨place, free⟩ := busy x mine
    refine effect.kept x ⟨?_, free, .inr (Nat.zero_le _)⟩ (by simp [Outside])
    change x.toNat < 0x4000000 + 8 * arena.used m ∨ _
    rw [used]
    exact place
  · intro zero
    rw [zero] at top
    change 0 = _ at top
    omega
  refine interval (by omega) fun x lo hi mine => ?_
  have := (busy x mine).1
  omega

/-- A new object spares the memory below the arena. -/
theorem fresh_spares (used : arena.used m = k) (few : k + (n + 7) / 8 ≤ 7 * 2 ^ 49 - 2 ^ 23)
    (f : Nat → BitVec 8) : Keeps Spared m (arena.take m n f) :=
  (fresh used few (fun _ => spared_busy) f).2.2.1

end BtcLean.Impl.ISA.RV64.Model
