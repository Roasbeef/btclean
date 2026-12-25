import BtcLean.Impl.ISA.X86.PayToHashBridge
import BtcLean.Impl.ISA.X86.PayToHashNext
import BtcLean.Impl.ISA.X86.PayToHashSigned

/-!
  # What stays the same during all scripts of a P2SH spend on x86-64

  Checked claims:
  * The inputs and the saved copy of the stack stay in place from the first
    opcode to the last one.
  * So do the code, the transaction and the fixed fields of the engine.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Segwit (Holds)
open BtcLean.Impl.ISA.Spend (flagWord)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.PayToHash.Tail (here layout links)

variable {p : Permissions} {H : GoHeap} {I J K : Word → Prop} {k : Site} {c d : Cursor}
  {u : State} {v w : View} {first m heap out : Memory} {cost extra n : Nat}
  {xs ys old : List (List UInt8)} {vm b data len room : Word} {rs : List (Word × Nat)}
  {flags : Script.Flags} {ctx : Script.SpendContext}

/-- Between two memories of a spend the inputs keep their values, new objects
may join them, and at most `cost` was taken from the heap. -/
structure Moved (p : Permissions) (H : GoHeap) (I J : Word → Prop) (cost : Nat) (m heap : Memory) :
    Prop where
  /-- The inputs are still inputs. -/
  more : ∀ x, I x → J x
  /-- They keep their values. -/
  same : ∀ x, I x → heap x = m x
  /-- What was taken from the heap. -/
  grown : H.Grown cost m heap
  /-- The assertion cache of the runtime stays valid. -/
  cached : writerAssert.Cached p H m → writerAssert.Cached p H heap

/-- Nothing happened yet. -/
theorem Moved.refl : Moved p H I I 0 m m := ⟨fun _ h => h, fun _ _ => rfl, .refl, fun h => h⟩

/-- Two parts of a spend. -/
theorem Moved.trans (h : Moved p H I J cost m heap) (l : Moved p H J K extra heap out) :
    Moved p H I K (cost + extra) m out :=
  ⟨fun x mem => l.more x (h.more x mem),
    fun x mem => (l.same x (h.more x mem)).trans (h.same x mem), h.grown.trans l.grown,
    fun valid => l.cached (h.cached valid)⟩

/-- Opcodes of one script. -/
theorem Trail.moved (h : Trail p H vm I J cost m heap) : Moved p H I J cost m heap :=
  ⟨h.more, h.same, h.grown, h.cached⟩

/-- Steps between two scripts. -/
theorem _root_.BtcLean.Impl.ISA.X86.Stage.moved {l : Segwit.Fields}
    (b : Stage p H layout rs (base k.old) k.g k.depth I m m l cost heap) :
    Moved p H I I cost m heap :=
  ⟨fun _ h => h, b.kept.frame.same, b.effect.grown, b.effect.cached⟩

/-- A range of inputs keeps its words. -/
theorem Moved.words (h : Moved p H I J cost m heap) (span : Span I b n) : Same heap m b n :=
  fun off k fits => Taproot.read_kept (P := fun x => heap x = m x) (fun _ h => h)
    ((span.field off k fits).mono h.same)

/-- The code and the tables stay in place. -/
theorem Moved.image (h : Moved p H I J cost m heap)
    (w : World p H J heap k.old k.g k.vm k.pair k.main k.depth) (guard : Span I (k.g + 16) 8)
    (image : Image p I m) : Image p J heap :=
  image.along (back w.frame guard h.more h.same) h.more

/-- The premises of the loop after such steps. -/
theorem Moved.world (h : Moved p H I J cost m heap)
    (w : World p H I m k.old k.g k.vm k.pair k.main k.depth)
    (script : ParseInput p (Around I k.old) m k.old k.g data room bs) :
    World p H I heap k.old k.g k.vm k.pair k.main k.depth ∧
      ∀ {data room bs}, ParseInput p (Around I k.old) m k.old k.g data room bs →
        ParseInput p (Around I k.old) heap k.old k.g data room bs :=
  ⟨w.after (w.frame.lifted h.grown h.same) h.grown script,
    fun script => script_after script (preserved_around h.same)⟩

/-- A script stays selected. -/
theorem Moved.script (h : Moved p H I J cost m heap)
    (script : ParseInput p (Around I old') m old' g data room bs) :
    ParseInput p (Around J old') heap old' g data room bs :=
  script_mono (script_after script (preserved_around h.same)) h.more

/-- Eight equal words are 64 equal bytes. -/
theorem eight (h : ∀ i < 8, readLE heap (b + word (8 * i)) 8 = readLE m (b + word (8 * i)) 8)
    {x : Word} (mem : (x - b).toNat < 64) : heap x = m x := by
  have part (q : Memory) := readLE_byte q (b + word (8 * ((x - b).toNat / 8)))
    (show 8 ≤ 8 by decide) (Nat.mod_lt (x - b).toNat (show 0 < 8 by decide))
  have at_ : b + word (8 * ((x - b).toNat / 8)) + word ((x - b).toNat % 8) = x := by
    rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add, Nat.div_add_mod, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [at_] at part
  rw [← part heap, ← part m, h _ (by omega)]

/-- The transaction stays in the engine between two scripts. -/
theorem Signs.over (h : Signs p H I vm flags ctx m) (t : Moved p H I J cost m heap)
    (before : Holds m vm v.fixed) (after : Holds heap vm w.fixed)
    (tx : v.flags = w.flags ∧ v.tx = w.tx ∧ v.input = w.input) :
    Signs p H J vm flags ctx heap := by
  have get (q : Nat × Nat × Word) (one : q ∈ v.fixed) (two : q ∈ w.fixed) :
      readLE heap (vm + word q.1) q.2.1 = readLE m (vm + word q.1) q.2.1 :=
    (after q two).trans (before q one).symm
  obtain ⟨f, t', i⟩ := tx
  have words (j : Nat) (lt : j < 8) :
      readLE heap (vm + 8 + word (8 * j)) 8 = readLE m (vm + 8 + word (8 * j)) 8 := by
    have := get (8 + 8 * j, 8, v.tx j) (by interval_cases j <;> simp)
      (by rw [t']; interval_cases j <;> simp)
    simpa [word, BitVec.ofNat_add, BitVec.add_assoc] using this
  have same (x : Word) (mem : Of p I vm x) : heap x = m x :=
    mem.2.elim (t.same x) (eight words)
  have more (x : Word) (mem : Of p I vm x) : Of p J vm x := ⟨mem.1, mem.2.imp_left (t.more x)⟩
  have eq := h.tx.body same
  have mask : readLE heap vm 4 = flagWord flags := by
    have := get (0, 4, v.flags) (by simp) (by simp [f])
    rw [show vm + word 0 = vm from BitVec.add_zero vm] at this
    exact this.trans h.mask
  exact
    { mask := mask
      tx := (h.tx.kept same).mono more
      sized := h.sized.kept same h.tx
      body := eq.trans h.body
      indexAt := (get (72, 8, v.input) (by simp) (by simp [i])).trans h.indexAt
      valid := by
        have eq := congrArg (fun b : TxBody => b.inputs.val.length) eq
        simp only [Spend.TxRead.body_inputs] at eq
        rw [eq]
        exact h.valid
      cache := (get (88, 8, 0) (by simp) (by simp)).trans h.cache
      cached := t.cached h.cached }

/-- The items on the stack, the saved copy of an earlier stack, and the fixed
fields of the engine, at the inputs `J` and the memory `m` of a spend that
started with `I` and `first`. -/
structure Stands (p : Permissions) (H : GoHeap) (I : Word → Prop) (first : Memory) (k : Site)
    (c : Cursor) (xs old : List (List UInt8)) (v : View) (cost : Nat) (J : Word → Prop)
    (m : Memory) : Prop where
  /-- The main stack. -/
  on : On p J k c xs m
  /-- The fixed fields of the engine. -/
  fixed : Holds m k.vm v.fixed
  /-- The headers of the saved stack. -/
  copy : Span p.readable v.saved.1 (24 * old.length) ∧ Span J v.saved.1 (24 * old.length)
  /-- The saved stack. -/
  kept : Stack p J v.saved.1 old m
  /-- The steps from the start of the spend. -/
  moved : Moved p H I J cost first m
  /-- The script is an input. -/
  text : Span J c.data c.bytes.length
  /-- The entry of the third script. -/
  place : c.index = 2 → (Span p.readable (v.list + 48) 24 ∧ Span J (v.list + 48) 24) ∧
    (v.list + 48).toNat % 8 = 0 ∧ SliceAt m (v.list + 48) c.data (word c.bytes.length) c.cap

/-- The premises of a signature check in the redeem script. -/
theorem Stands.third (h : Stands p H I first k c xs old v cost J m) (index : c.index = 2)
    (sep : v.separator = 0) : Third p J k.vm v.list c m :=
  have ⟨slot, even, header⟩ := h.place index
  { table := h.fixed (128, 8, v.list) (by simp)
    separator := (h.fixed (168, 8, v.separator) (by simp)).trans sep
    legacy := h.fixed (392, 8, 0) (by simp)
    slot := slot
    even := even
    header := header
    text := h.text }

/-- Opcodes keep all of this. -/
theorem Stands.along (h : Stands p H I first k c xs old v cost J m) (on : On p K k d ys heap)
    (t : Trail p H k.vm J K extra m heap)
    (script : d.data = c.data ∧ d.cap = c.cap ∧ d.index = c.index ∧ d.bytes = c.bytes) :
    Stands p H I first k d ys old v (cost + extra) K heap where
  on := on
  fixed := View.along h.fixed t
  copy := ⟨h.copy.1, h.copy.2.mono t.more⟩
  kept := h.kept.after t.more t.same (t.moved.words h.copy.2)
  moved := h.moved.trans t.moved
  text := by rw [script.1, script.2.2.2]; exact h.text.mono t.more
  place index := by
    obtain ⟨slot, even, header⟩ := h.place (script.2.2.1.symm.trans index)
    rw [script.1, script.2.1, script.2.2.2]
    refine ⟨⟨slot.1, slot.2.mono t.more⟩, even, ?_⟩
    simpa only [word, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
      (t.moved.words slot.2).header (k := 0) (by decide)
        (by simpa only [word, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using header)

/-- The loop is at an opcode. -/
def Here (p : Permissions) (H : GoHeap) (I : Word → Prop) (first : Memory) (k : Site)
    (c : Cursor) (xs old : List (List UInt8)) (v : View) (cost : Nat) (t : State) : Prop :=
  ∃ J, Ready p H J k c t ∧ Stands p H I first k c xs old v cost J t.mem

/-- The loop is behind an opcode, which returned nil. -/
def Gone (p : Permissions) (H : GoHeap) (I : Word → Prop) (first : Memory) (k : Site)
    (c : Cursor) (xs old : List (List UInt8)) (v : View) (cost : Nat) (t : State) : Prop :=
  ∃ J, Passed p H J k c t ∧ Stands p H I first k c xs old v cost J t.mem

/-- The result of an opcode. -/
theorem Stands.went (h : Stands p H I first k c xs old v cost J m)
    (t : Went p H J k d ys extra m u)
    (script : d.data = c.data ∧ d.cap = c.cap ∧ d.index = c.index ∧ d.bytes = c.bytes) :
    Gone p H I first k d ys old v (cost + extra) u :=
  t.imp fun _ t => ⟨t.1, h.along t.2.1 t.2.2 script⟩

/-- The next opcode of the script. -/
theorem Gone.next (h : Gone p H I first k c xs old v cost u) (some' : 0 < xs.length)
    (few : xs.length ≤ 1000) (bound : c.bytes.length ≤ 10000) (more : c.pos < c.bytes.length)
    (valid : Spend.Parses (c.bytes.drop c.pos)) :
    CheckedArrives p u
      (Here p H I first k { c with ordinal := c.ordinal + 1 } xs old v cost) := by
  obtain ⟨J, passed, s⟩ := h
  exact arrives_mono (Went.next ⟨J, passed, s.on, .refl⟩ some' few bound more valid)
    fun u ⟨K, ready, on, trail⟩ => ⟨K, ready, by simpa using s.along on trail ⟨rfl, rfl, rfl, rfl⟩⟩

end BtcLean.Impl.ISA.X86.PayToHash
