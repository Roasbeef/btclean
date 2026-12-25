import BtcLean.Impl.ISA.HandlerNumbers
import BtcLean.Impl.ISA.HandlerPush
import BtcLean.Impl.ISA.HeapScriptAppend
import BtcLean.Impl.ISA.RV64.DigestCode
import BtcLean.Impl.ISA.RV64.HashRoutine
import BtcLean.Impl.ISA.RV64.LoopFrame
import BtcLean.Impl.ISA.RV64.LoopOpcode
import BtcLean.Impl.ISA.RV64.NumberNip

/-!
  # The hash opcodes of btcd on RV64

  A hash opcode replaces the top item of the main stack with its digest. The
  proof here is for any function with the shape that the five functions share.

  Checked claims:
  * On an empty stack the function returns an error.
  * Otherwise the digest replaces the top item, and the function returns nil.
-/

namespace BtcLean.Impl.ISA.RV64.Digest

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.Loop
open BtcLean.Impl.ISA.Segwit (covers look misses puts)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script

variable {G : Ground} {lib : Library} {out : State → Prop} {m heap : Memory} {r : Nat → Word}
  {base type entry f link : Word} {img : Array (BitVec 8)} {q : DigestLayout} {d depth fee : Nat}
  {hash : List UInt8 → List UInt8} {items : List Item}

/-- The rule of a hash opcode on the main stack. -/
def hashStack (hash : List UInt8 → List UInt8) :
    List (List UInt8) → Except ScriptError (List (List UInt8))
  | [] => .error .invalidStackOperation
  | x :: rest => .ok (hash x :: rest)

/-- What a hash opcode needs besides its own code. -/
structure DigestNeeds (G : Ground) (lib : Library) (q : DigestLayout) (type entry : Word)
    (depth fee : Nat) (hash : List UInt8 → List UInt8) : Prop where
  /-- The removal of the top item. -/
  nip : Linked G.p G.I G.start (btcdRV64NipNBase, btcdRV64NipN)
  /-- The removal from an empty stack fails. -/
  none : NipFails G lib
  /-- The allocator. -/
  make : ArrayRoutine G.p lib G.H G.I G.start type q.wide
  /-- The hash function. -/
  run : HashRoutine G.p lib G.H G.I G.start entry q.wide depth fee hash
  /-- The word of the write barrier is zero. -/
  barrier : DataAccess G.p.readable btcdRV64Barrier 4 ∧ Span G.I btcdRV64Barrier 4 ∧
    readLE G.start btcdRV64Barrier 4 = 0
  /-- The digest fills the array. -/
  size : ∀ bytes, (hash bytes).length = q.wide

/-- The push of the array as a step on the main stack. -/
theorem push_step {obj : Word} (code : DigestCode G.p base img q type entry)
    (text : Linked G.p G.I G.start (base, img))
    (barrier : DataAccess G.p.readable btcdRV64Barrier 4 ∧ Span G.I btcdRV64Barrier 4 ∧
      readLE G.start btcdRV64Barrier 4 = 0) (sp : r 2 = f)
    (e : Stage G ⟨f, d, q.size + 48⟩ heap) (read : Span G.p.readable f (q.size + 48))
    (vm : readLE heap (f + word (q.size + 40)) 8 = G.vm) (st : Items G items heap)
    (few : items.length < 1003) (slot : readLE heap (f + word (q.size - 8)) 8 = obj)
    (reg : q.wide = 20 → r 6 = obj) :
    CheckedArrives G.p ⟨base + word q.copied, r, heap⟩ fun t => t.pc = base + word q.pushed ∧
      t.regs 2 = f ∧ t.regs 27 = r 27 ∧
      t.mem = StackPush.write heap G.vm G.main items.length obj (word q.wide) (word q.wide) := by
  obtain ⟨low, high, even8, small⟩ := code.fits
  have fr := e.frame
  obtain ⟨access, own, off0⟩ := barrier
  have main0 : G.main.toNat + 24 * 1003 ≤ 2 ^ 64 := e.rows.write.1
  have place := e.slot_in items.length few
  obtain ⟨lined, lined'⟩ := e.lined
  have engine := e.read.1
  have row : Span G.p.writable (StackPush.slot G.main items.length) 24 :=
    e.rows.write.field (24 * items.length) 24 (by omega)
  have base8 : G.vm + 288 + 8 = G.vm + 296 := by rw [BitVec.add_assoc]; rfl
  have limit : G.vm + 288 + 16 = G.vm + 304 := by rw [BitVec.add_assoc]; rfl
  have header : NewEngine.SliceAt heap (G.vm + 288) G.main (word items.length) (word 1003) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [show G.vm + 288 + 0 = G.vm + 288 from BitVec.add_zero _]
      exact (fr.read e.fixed.1).trans e.header.1
    · rw [base8]
      exact st.1
    rw [limit]
    exact (fr.read (by simpa using e.fixed.2.field 0 8 (by decide))).trans e.header.2.1
  have update : DataAccess G.p.writable (G.vm + 296) 8 := by
    refine ⟨?_, e.depth.write⟩
    rw [BitVec.toNat_add, show (296 : Word).toNat = 296 from rfl]
    omega
  have inner : Part (StackPush.slot G.main items.length, 24) (G.main, 24 * 1003) := slot_part few
  have far : DisjointRead G.main (24 * 1003) btcdRV64Barrier 4 :=
    fun i hi => e.rows.apart _ (own.2 i hi)
  have far' : DisjointRead (StackPush.slot G.main items.length) 24 btcdRV64Barrier 4 :=
    ((Apart.of_reads (r := (btcdRV64Barrier, 4)) far).mono inner).reads
  have rowFrame : DisjointRead G.main (24 * 1003) f (q.size + 48) := by
    have := (e.rows.frame fr (off := 0) (l := q.size + 48) (by dsimp only; omega)).flip
    rwa [show f + word 0 = f from BitVec.add_zero _] at this
  have rowFrame' : DisjointRead (StackPush.slot G.main items.length) 24 f (q.size + 48) :=
    ((Apart.of_reads (r := (f, q.size + 48)) rowFrame).mono inner).reads
  have depthFrame : DisjointRead (G.vm + 296) 8 f (q.size + 48) := by
    have := (e.depth.frame fr (off := 0) (l := q.size + 48) (by dsimp only; omega)).flip
    rwa [show f + word 0 = f from BitVec.add_zero _] at this
  exact code.push (text.now fr) sp vm slot reg read fr.aligned e.read lined header few update row
    (by rw [place]; omega) access ((fr.read own).trans off0)
    (fun i hi => e.depth.apart _ (own.2 i hi)) far' depthFrame rowFrame'

/-- The end of a hash opcode: the push of the array and the return. -/
theorem push_run {a : StackArea} {J : Word → Prop} {obj : Word} {bytes : List UInt8} {cost : Nat}
    (code : DigestCode G.p base img q type entry) (text : Linked G.p G.I G.start (base, img))
    (needs : DigestNeeds G lib q type entry depth fee hash) (e0 : Stage G a m)
    (even : link &&& ~~~1 = link) (sp : r 2 = f) (g : r 27 = G.g)
    (b : Body G f d q.size 40 (home G) m cost [(0, link), (q.size + 40, G.vm)] heap)
    (st : Items G items heap) (few : items.length < 1003)
    (slot : readLE heap (f + word (q.size - 8)) 8 = obj) (reg : q.wide = 20 → r 6 = obj)
    (long : bytes.length = q.wide)
    (seen : (⟨obj, q.wide, bytes⟩ : Item).At G.p (fun y => G.I y ∨ J y) heap)
    (live : ∀ y, J y → G.H.live heap y ∧ ¬G.H.live m y)
    (k : ∀ t : State, t.pc = link → t.regs 2 = f + word q.size → t.regs 27 = G.g →
      t.regs 10 = 0 →
      GoSpent G.H (f + word q.size) (spots G.vm G.main (f + word (q.size + 8)) 40) cost m t.mem →
      Pushed G items bytes m t.mem → Served G.p lib out t) :
    Served G.p lib out ⟨base + word q.copied, r, heap⟩ := by
  obtain ⟨low, high, even8, small⟩ := code.fits
  have e := b.stage
  refine .block (push_step code text needs.barrier sp e b.low.1
    (b.words (q.size + 40, G.vm) (by simp)) st few slot reg)
      fun ⟨_, r1, m1⟩ ⟨pc1, sp1, g1, mem1⟩ => ?_
  dsimp only at pc1 sp1 g1 mem1
  subst pc1
  have off : ∀ y, J y → Outside [(G.vm + 296, 8), (G.main, 24 * 1003)] y := by
    intro y mem r one
    have free := (live y mem).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl
    · exact e0.depth.clear free
    exact e0.rows.clear free
  obtain ⟨spent, stacked⟩ := e.push (slots := f + word 0) (n := 0) st few seen off
  dsimp only at spent stacked
  rw [long, ← mem1] at spent stacked
  have b1 := b.step spent (by simp [Avoids]) (by omega) (by omega)
  have fr1 := b1.stage.frame
  have load := b1.words.get (off := 0) rfl
  rw [show f + word 0 = f from BitVec.add_zero _] at load
  refine .block (code.done (text.now fr1) sp1 load even
    (by simpa [word] using fr1.load (off := 0) (by dsimp only; omega) rfl))
    fun t ⟨pc, sp, g2, zero, mem⟩ => k t pc sp (g2.trans (g1.trans g)) zero ?_ ?_
  · rw [mem]
    exact b1.spent
  rw [mem]
  exact ⟨J, ⟨obj, q.wide, bytes⟩, fun y own =>
    ⟨spent.grown.live y (live y own).1, (live y own).2⟩, rfl, stacked⟩

/-- The copies of the digest change the frame and the new array. The array was
free at the start of the stretch. -/
theorem copy_spent {obj : Word} {size wide cost : Nat} {l : Nat} {m2 m5 m6 : Memory}
    (fr : GoFrame G.p G.H ⟨f, d, size + 48⟩ G.g G.I G.start m5)
    (spent : GoSpent G.H f [(f + word 8, l)] cost m2 m5)
    (own : GoOwned G.p G.H ⟨f, d, size + 48⟩ G.I obj wide m5)
    (free : ∀ i < wide, ¬G.H.live m2 (obj + word i)) (fits : l ≤ size)
    (writes : Changes [(f + word 8, l), (obj, wide)] m5 m6) :
    GoSpent G.H f [(f + word 8, l)] cost m2 m6 ∧ ∀ y, G.H.live m5 y → G.H.live m6 y := by
  obtain ⟨mid, one, two⟩ := Changes.last (side := (obj, wide)) (rs := [(f + word 8, l)])
    (writes.mono fun r mem => by simpa [or_comm] using mem)
  have first : GoSpent G.H f [(f + word 8, l)] 0 m5 mid :=
    .slots fr one (by dsimp only; omega) (.head _)
  exact ⟨(spent.trans first).fill free two, fun y live =>
    (GoSpent.store (rs := [(obj, wide)]) (own.after first.grown) (.head _) two).grown.live y
      (first.grown.live y live)⟩

/-- A continuation of the opcode function on a stack with an item on top. -/
def Continues (G : Ground) (lib : Library) (out : State → Prop) (hash : List UInt8 → List UInt8)
    (q : DigestLayout) (f link : Word) (m : Memory) (cost : Nat) (x : Item) (rest : List Item) :
    Prop :=
  ∀ t : State, t.pc = link → t.regs 2 = f + word q.size → t.regs 27 = G.g → t.regs 10 = 0 →
    GoSpent G.H (f + word q.size) (spots G.vm G.main (f + word (q.size + 8)) 40) cost m t.mem →
    Pushed G rest (hash x.bytes) m t.mem → Served G.p lib out t

/-- The function from the return of the hash function to its own return. The
memory `m2` is the one before the allocation. -/
theorem copy_run {a : StackArea} {obj : Word} {x : Item} {rest : List Item} {cost : Nat}
    {m2 : Memory} (code : DigestCode G.p base img q type entry)
    (text : Linked G.p G.I G.start (base, img))
    (needs : DigestNeeds G lib q type entry depth fee hash) (e0 : Stage G a m)
    (even : link &&& ~~~1 = link) (sp : r 2 = f) (g : r 27 = G.g)
    (b : Body G f d q.size 40 (home G) m 0 [(0, link), (q.size + 40, G.vm)] m2)
    (st : Items G rest m2) (few : rest.length < 1003) (fr : GoFrame G.p G.H ⟨f, d, q.size + 48⟩
      G.g G.I G.start heap) (spent : GoSpent G.H f [(f + word 8, q.size - 8)] cost m2 heap)
    (slot : readLE heap (f + word (q.size - 8)) 8 = obj)
    (own : GoOwned G.p G.H ⟨f, d, q.size + 48⟩ G.I obj q.wide heap)
    (free : ∀ i < q.wide, ¬G.H.live m2 (obj + word i))
    (digest : ∀ i < q.wide, heap (f + word 8 + word i) = ((hash x.bytes).getD i 0).toBitVec)
    (k : Continues G lib out hash q f link m cost x rest) :
    Served G.p lib out ⟨base + word q.hashed, r, heap⟩ := by
  obtain ⟨low, high, even8, small⟩ := code.fits
  have read : Span G.p.readable f (q.size + 48) := fr.held.base fr.held.read
  have write : Span G.p.writable f (q.size + 48) := fr.held.base fr.held.write
  have gap : DisjointRead obj q.wide f (q.size + 48) := by
    have := (own.frame fr (off := 0) (l := q.size + 48) (by dsimp only; omega)).flip
    rwa [show f + word 0 = f from BitVec.add_zero _] at this
  refine .block (code.copy (text.now fr) sp slot read write fr.aligned own.write gap)
    fun ⟨_, r1, m1⟩ ⟨pc1, sp1, g1, reg1, writes, bytes⟩ => ?_
  dsimp only at pc1 sp1 g1 reg1 writes bytes
  subst pc1
  obtain ⟨whole, stay⟩ := copy_spent (size := q.size) (m6 := m1) fr spent own free (by omega)
    (writes.parts fun r one => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at one
      rcases one with rfl | rfl
      · exact ⟨_, .head _, fun y (hit : _ < _) => show _ < q.size - 8 by dsimp only at hit ⊢; omega⟩
      exact ⟨_, .tail _ (.head _), .refl⟩)
  have b1 := b.step (o := 8) (n := q.size - 8) (whole.wider (by simp) le_rfl)
    (by simp [Avoids]; omega) (by omega) (by omega)
  have st1 := b.stage.same st whole (by dsimp only; omega)
  rw [Nat.zero_add] at b1
  have slot1 : readLE m1 (f + word (q.size - 8)) 8 = obj := by
    refine (writes.read fun r one => ?_).trans slot
    simp only [List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl
    · exact fr.clear (.inl (by omega)) (by dsimp only; omega) (by dsimp only; omega)
    exact gap.field (q.size - 8) 8 (by omega)
  have long := needs.size x.bytes
  have at_ (y : Word) : obj + BitVec.ofNat 64 (y - obj).toNat = y := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  refine push_run (J := fun y => (y - obj).toNat < q.wide) code text needs e0 even sp1
    (g1.trans g) b1 st1 few slot1 reg1 long ⟨⟨?_, fun i lt => ⟨?_, .inr ?_⟩⟩, fun i lt => ?_, ?_,
      long.le, by dsimp only; omega⟩ (fun y inside => ⟨?_, fun old => ?_⟩) k
  · rw [long]
    exact own.read.1
  · exact own.read.2 i (by simpa [long] using lt)
  · dsimp only at lt ⊢
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    omega
  · dsimp only at lt ⊢
    rw [bytes i (by omega), digest i (by omega), List.getD_eq_getElem _ _ lt]
  · dsimp only
    omega
  · have safe := own.safe.2 _ inside
    rw [at_] at safe
    exact stay y safe.live
  have new := free _ inside
  rw [word, at_] at new
  exact new (b.spent.grown.live y old)

/-- The frame after the item is saved. -/
private theorem look_saved {n : Nat} (low : 112 ≤ n) (high : n ≤ 176) (vm ptr len cap : Word) :
    ([(0, link), (n + 40, vm), (n - 16, ptr), (n - 32, len), (n - 24, cap)] :
      List (Nat × Word)).map (fun r => look r.1 [(n - 24, 8, cap), (n - 32, 8, len),
        (n - 16, 8, ptr)] (([(0, link), (n + 40, vm)] : List (Nat × Word)).lookup r.1)) =
      ([(0, link), (n + 40, vm), (n - 16, ptr), (n - 32, len), (n - 24, cap)] :
        List (Nat × Word)).map (fun r => some r.2) := by
  interval_cases n <;> rfl

/-- The frame after the address of the array is saved. -/
private theorem look_array {n : Nat} (low : 112 ≤ n) (high : n ≤ 176)
    (vm ptr len cap obj : Word) :
    ([(0, link), (n - 8, obj)] : List (Nat × Word)).map (fun r => look r.1 [(n - 8, 8, obj)]
        (([(0, link), (n + 40, vm), (n - 16, ptr), (n - 32, len), (n - 24, cap)] :
          List (Nat × Word)).lookup r.1)) =
      ([(0, link), (n - 8, obj)] : List (Nat × Word)).map (fun r => some r.2) := by
  interval_cases n <;> rfl

/-- A change of a part of the frame is a change of the frame. -/
theorem inside_frame {k l cost : Nat} {m2 m3 : Memory}
    (h : GoSpent G.H f [(f + word 8, k)] cost m2 m3) (fits : k ≤ l) :
    GoSpent G.H f [(f + word 8, l)] cost m2 m3 :=
  ⟨h.grown, fun x safe off => h.kept x safe fun r one => by
    obtain rfl := List.mem_singleton.mp one
    exact fits.trans (off _ (.head _))⟩

/-- The function from the return of the removal to its own return. -/
theorem item_run {a : StackArea} {x : Item} {rest : List Item}
    (code : DigestCode G.p base img q type entry) (text : Linked G.p G.I G.start (base, img))
    (needs : DigestNeeds G lib q type entry depth fee hash) (e0 : Stage G a m)
    (even : link &&& ~~~1 = link) (sp : r 2 = f) (g : r 27 = G.g) (deep : depth ≤ d)
    (b : Body G f d q.size 40 (home G) m 0 [(0, link), (q.size + 40, G.vm)] heap)
    (st : Items G rest heap) (few : rest.length < 1003) (seen : x.At G.p G.I heap)
    (ptr : r 10 = x.ptr) (len : r 11 = word x.bytes.length) (cap : r 12 = word x.cap)
    (fine : r 13 = 0) (room : G.H.charge q.wide + fee ≤ G.H.room m)
    (k : Continues G lib out hash q f link m (G.H.charge q.wide + fee) x rest) :
    Served G.p lib out ⟨base + word q.popped, r, heap⟩ := by
  obtain ⟨low, high, even8, small⟩ := code.fits
  obtain ⟨read, write, align⟩ := b.low
  have e2 := code.even q.made (by simp)
  have e3 := code.even q.hashed (by simp)
  have have0 := b.spent.grown.room
  refine .block (code.make (text.now b.stage.frame) sp fine write align)
    fun ⟨_, r1, m1⟩ ⟨pc1, back1, sp1, g1, type1, mem1⟩ => ?_
  dsimp only at pc1 back1 sp1 g1 type1 mem1
  rw [ptr, len, cap] at mem1
  subst pc1
  have cover1 : covers [(0, q.size), (q.size + 8, 40)] [(q.size - 24, 8, word x.cap),
      (q.size - 32, 8, word x.bytes.length), (q.size - 16, 8, x.ptr)] = true := by
    simp only [covers, List.all_cons, List.all_nil, List.any_cons, Bool.and_true, Bool.or_eq_true,
      Bool.and_eq_true, Nat.ble_eq]
    omega
  have b1 := b.puts (by decide) cover1 (look_saved (link := link) low high G.vm x.ptr
    (word x.bytes.length) (word x.cap))
  have st1 := b.puts_items (by decide) cover1 st
  rw [← mem1] at b1 st1
  have fr1 := b1.stage.frame
  refine needs.make _ d out rfl (by dsimp only; rw [back1]; exact e2)
    (by dsimp only; rw [sp1, g1, g]; exact fr1.enter le_rfl (by dsimp only; omega)) type1
    (by have := b1.spent.grown.room; dsimp only; omega)
    fun ⟨_, r2, m2⟩ ⟨pc2, sp2, g2⟩ view allow free live spent2 => ?_
  dsimp only at pc2 sp2 g2 view allow free live spent2
  rw [back1] at pc2
  rw [sp1] at spent2 sp2
  subst pc2
  have b2 := b1.step (o := 8) (n := 8) (spent2.wider (by simp) le_rfl)
    (by simp [Avoids]; omega) (by omega) (by omega)
  have own2 := GoOwned.fresh fr1 view allow free live
  have fr2 := b2.stage.frame
  refine .block (code.hash (text.now fr2) sp2 (b2.words (q.size - 16, x.ptr) (by simp))
    (b2.words (q.size - 32, word x.bytes.length) (by simp))
    (b2.words (q.size - 24, word x.cap) (by simp)) read write align)
    fun ⟨_, r3, m3⟩ ⟨pc3, back3, sp3, g3, ptr3, len3, cap3, mem3⟩ => ?_
  dsimp only at pc3 back3 sp3 g3 ptr3 len3 cap3 mem3
  subst pc3
  have cover3 : covers [(0, q.size), (q.size + 8, 40)] [(q.size - 8, 8, r2 10)] = true := by
    simp only [covers, List.all_cons, List.all_nil, List.any_cons, Bool.and_true, Bool.or_eq_true,
      Bool.and_eq_true, Nat.ble_eq]
    omega
  have b3 := b2.puts (by decide) cover3 (look_array (link := link) low high G.vm x.ptr
    (word x.bytes.length) (word x.cap) (r2 10))
  have own3 := (b2.puts_inside (by decide) cover3).1.owned own2
  have spent3 : GoSpent G.H f [(f + word 8, q.size - 8)] 0 m2
      (puts m2 f [(q.size - 8, 8, r2 10)]) :=
    .slots fr2 (.store (width := 8) (off := q.size - 16) (.head _) (by omega) (by
      rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
      congr 2
      omega) _ _) (by dsimp only; omega) (.head _)
  rw [← mem3] at b3 own3 spent3
  have fr3 := b3.stage.frame
  obtain ⟨span, holds, short, legal, below⟩ := b.stage.item b3.stage seen
  have thread3 : r3 27 = G.g := g3.trans (g2.trans (g1.trans g))
  have large : (word x.cap).toNat = x.cap := by
    rw [word, BitVec.toNat_ofNat]
    omega
  refine needs.run ⟨_, r3, m3⟩ x.bytes out {
    pc := rfl
    even := by dsimp only; rw [back3]; exact e3
    frame := by dsimp only; rw [sp3, thread3]; exact fr3.enter deep (by dsimp only; omega)
    source := by
      dsimp only
      rw [sp3, ptr3]
      exact .input (fr3.enter deep (by dsimp only; omega)) (span.mono fun _ h => h.1)
        (span.mono fun _ h => h.2)
    contents := by dsimp only; rw [ptr3]; exact holds
    size := ⟨len3, by dsimp only; rw [cap3, large]; exact legal, by
      dsimp only; rw [cap3, large]; exact below⟩
    small := short }
    (by have := b3.spent.grown.room; dsimp only; omega)
    fun ⟨_, r4, m4⟩ ⟨pc4, sp4, g4⟩ digest spent4 => ?_
  dsimp only at pc4 sp4 g4 digest spent4
  rw [back3] at pc4
  rw [sp3] at sp4 digest spent4
  subst pc4
  have b4 := b3.step (o := 8) (n := 56) (spent4.wider (by simp) le_rfl)
    (by simp [Avoids]; omega) (by omega) (by omega)
  have total := ((inside_frame spent2 (l := q.size - 8) (by omega)).trans spent3).trans
    (inside_frame spent4 (by omega))
  exact copy_run (x := x) code text needs e0 even sp4 (g4.trans thread3)
    { b1 with words := fun r one => b1.words r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at one ⊢
        tauto) }
    st1 few b4.stage.frame total (b4.words (q.size - 8, r2 10) (by simp)) (spent4.owned own3) free
    digest k

/-- A hash opcode of btcd replaces the top item with its digest. -/
theorem digest_run {j : Job} {op : UInt8} (code : TextAccess j.p base img.size →
      DigestCode j.p base img q type entry)
    (known : ∀ v m, Given j v m → Linked j.p v.I m (base, img) ∧
      DigestNeeds (ground j v m) lib q type entry depth fee hash)
    (cost : j.H.charge q.wide + fee ≤ j.fee) (box : j.H.charge 24 ≤ j.fee)
    (deep : q.size + 136 ≤ j.need ∧ q.size + depth ≤ j.need) :
    StackRuns j lib base opcodeArgs op fun _ => hashStack hash := by
  intro v ⟨_, r, m⟩ _ ⟨pc, even, stack, thread, args, given⟩
  obtain ⟨-, -, -, -, engine⟩ := args
  dsimp only at pc even stack thread engine given
  subst pc
  obtain ⟨text, needs⟩ := known v m given
  have ready := code text.1
  obtain ⟨low, high, even8, small⟩ := ready.fits
  obtain ⟨items, eq, st, bound⟩ := given.items
  have e := given.stage
  have area := given.area
  have enough := given.enough
  obtain ⟨f, base'⟩ : ∃ f, v.a.sp = f + word q.size :=
    ⟨v.a.sp - word q.size, (BitVec.sub_add_cancel _ _).symm⟩
  replace e : Stage (ground j v m) ⟨f + word q.size, v.a.depth, 48⟩ m := by
    rw [← base', ← area.2]
    exact e
  obtain ⟨read, write, align⟩ := e.under (by omega) even8
  obtain ⟨guard, -⟩ := e.guard (by dsimp only; omega)
  refine .block (ready.start text.2.2 (stack.trans base') engine
    (by have := e.read.field 0 1 (by decide)
        exact ⟨Nat.mod_one _, by rwa [BitVec.add_zero] at this⟩)
    (by rw [thread]; exact guard)
    (by
      have limit : (readLE m (v.g + 16) 8).toNat + v.a.depth ≤ (f + word q.size).toNat :=
        e.frame.bound
      rw [thread]
      omega) (by have := write.1; omega) write align)
    fun ⟨_, r0, m0⟩ ⟨pc0, back0, sp0, g0, self0, zero0, mem0⟩ => ?_
  dsimp only at pc0 back0 sp0 g0 self0 zero0 mem0
  subst pc0
  have cover : covers [(0, q.size), (q.size + 8, 40)]
      [(0, 8, r 1), (0, 8, r 1), (q.size + 40, 8, j.pl.vm)] = true := by
    simp only [covers, List.all_cons, List.all_nil, List.any_cons, Bool.and_true, Bool.or_eq_true,
      Bool.and_eq_true, Nat.ble_eq]
    omega
  have b0 : Body (ground j v m) f (j.need - q.size) q.size 40 (home (ground j v m)) m 0
      [(0, r 1), (q.size + 40, j.pl.vm)] m0 := by
    rw [mem0]
    exact Body.enter e (by decide) (by omega) even8 (fun _ h => h) cover
      (by simp [look, misses]; omega)
  have st0 : Items (ground j v m) items m0 := by
    rw [mem0]
    exact Body.enter_items (args := 40) e (by decide) (by omega) even8 cover st
  have finish (cost : Nat) (le : cost ≤ j.fee) (at_ : Word) (t : State) (pc : t.pc = r 1)
      (sp : t.regs 2 = f + word q.size) (g : t.regs 27 = v.g)
      (spent : GoSpent j.H (f + word q.size) (spots j.pl.vm j.pl.main (f + word (q.size + 8)) 40)
        cost m t.mem)
      (answer : Answer (ground j v m) m (hashStack hash (items.map Item.bytes)) (t.regs 10) t.mem) :
      Back ⟨at_, r, m⟩ t ∧ Loop.StackAfter j v m (hashStack hash v.st.stack) (t.regs 10) t.mem := by
    refine ⟨⟨pc, sp.trans (base'.symm.trans stack.symm), g.trans thread.symm⟩, ?_⟩
    rw [← eq] at answer
    refine answer.after le ?_
    rwa [base', show f + word q.size + word 8 = f + word (q.size + 8) by
      rw [BitVec.add_assoc, word, word, word, ← BitVec.ofNat_add]]
  have thread0 : r0 27 = (ground j v m).g := g0.trans thread
  have e1 := ready.even q.popped (by simp)
  have less : j.H.room m ≤ j.H.room m0 + 0 := b0.spent.grown.room
  have calls : Calls (ground j v m) (j.need - q.size) btcdRV64NipNBase
      ⟨btcdRV64NipNBase, r0, m0⟩ :=
    ⟨rfl, by dsimp only; rw [back0]; exact e1, thread0, by
      dsimp only
      rw [sp0]
      exact b0.stage.enter le_rfl (by dsimp only; omega)⟩
  cases items with
  | nil =>
    refine needs.none _ _ _ calls (by omega) st0 self0 zero0
      (by change j.H.charge 24 ≤ j.H.room m0; omega)
      fun ⟨_, r1, m1⟩ ⟨pc1, sp1, g1⟩ spent bad => ?_
    dsimp only at pc1 sp1 g1 spent bad
    rw [back0] at pc1
    subst pc1
    rw [sp0] at spent sp1
    have b1 := b0.step (o := 8) (n := 16) (spent.wider (by simp) le_rfl)
      (by simp [Avoids]) (by omega) (by omega)
    rw [Nat.zero_add] at b1
    have access : DataAccess j.p.readable (f + word 0) 8 :=
      b1.stage.frame.load (by dsimp only; omega) rfl
    have load : readLE m1 (f + word 0) 8 = r 1 := b1.words (0, r 1) (.head _)
    rw [show f + word 0 = f from BitVec.add_zero _] at load access
    refine .block (ready.fail (text.now b1.stage.frame) sp1 bad load even access)
      fun t ⟨pc, sp, g, err, mem⟩ => .done (finish _ box _ t pc sp (g.trans (g1.trans thread0))
        (by rw [mem]; exact b1.spent) err)
  | cons x rest =>
    rw [List.length_cons] at bound
    refine .block (nipSome needs.nip calls (by omega) st0 bound self0 zero0)
      fun ⟨_, r1, m1⟩ ⟨⟨pc1, sp1, g1⟩, ptr1, len1, cap1, fine1, spent, count⟩ => ?_
    dsimp only at pc1 sp1 g1 ptr1 len1 cap1 fine1 spent count
    rw [back0] at pc1
    subst pc1
    rw [sp0] at spent sp1
    have b1 := b0.step (o := 8) (n := 0) (spent.wider (by simp [home]) le_rfl)
      (by simp [Avoids]) (by omega) (by omega)
    have st1 := b0.stage.popped (front := [x]) (o := 8) (n := 0) st0
      (spent.wider (by simp) le_rfl) (by dsimp only; omega) count
    exact item_run ready text needs e even sp1 (g1.trans thread0) (by omega) b1 st1 (by omega)
      (b0.stage.item b1.stage (Stage.peek st0)) ptr1 len1 cap1 fine1
      (cost.trans enough) fun t pc sp g err spent push => .done (finish _ cost _ t pc sp g spent
        (by rw [err]; exact push.answer))

end BtcLean.Impl.ISA.RV64.Digest
