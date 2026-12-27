import BtcLean.Impl.ISA.RV64.KeyPathOpen
import BtcLean.Impl.ISA.RV64.LeafCode
import BtcLean.Impl.ISA.RV64.ScanAny
import BtcLean.Impl.ISA.RV64.SteadyCache
import BtcLean.Impl.ISA.RV64.TreePathMark
import BtcLean.Impl.ISA.RV64.TreePathRun

/-!
  # A Taproot script path that ends before its script runs on btcd RV64

  After a valid commitment verifyWitnessProgram looks at the leaf version, and
  for a tapscript at its opcodes.

  Checked claims:
  * For a leaf version other than 0xc0, and for a tapscript with an OP_SUCCESS
    opcode by the independent scan, every run marks the Taproot data and returns
    nil.
  * For every other tapscript every run reaches the execution part.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessTree

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Taproot (ReadyIn)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (verify verifyArea InVerify)
open BtcLean.Impl.ISA.Scan (found)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g vm o link data room : Word}
  {depth cost fee : Nat} {I : Word → Prop} {start m : Memory} {s t : State}
  {post : State → Prop} {l : Fields} {script : List UInt8}

/-- What a stretch of the function leaves alone. -/
structure Rests (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start : Memory) (cost : Nat) (m : Memory) : Prop where
  /-- The frame, with the inputs unchanged. -/
  frame : GoFrame p H ⟨sp, depth, 424⟩ g I start m
  /-- The assertion cache is valid. -/
  cached : writerAssert.Cached p H m
  /-- The heap that was spent. -/
  grown : H.Grown cost start m
  /-- The return address of the caller is unchanged. -/
  outer : readLE m (sp + word 384) 8 = readLE start (sp + word 384) 8

/-- The parts of the frame that the function uses spare the word above it. -/
theorem Rests.of (f : GoFrame p H ⟨sp, depth, 424⟩ g I start start)
    (h : GoLocals writerAssert p H ⟨sp, depth, 424⟩ g I start start verifyArea l cost m) :
    Rests p H sp g depth I start cost m where
  frame := h.frame
  cached := h.cached
  grown := h.effect.grown
  outer := by
    refine h.effect.read (f.slot (off := 384) (k := 8) (show 392 ≤ 424 by decide)) fun q mem => ?_
    obtain ⟨b, area, rfl⟩ := List.mem_map.mp mem
    simp only [verifyArea, List.mem_cons, List.not_mem_nil, or_false] at area
    rcases area with rfl | rfl
    · exact f.clear (off := 384) (k := 8) (l := 0) (n := 384) (.inl le_rfl)
        (show 392 ≤ 424 by decide) (show 384 ≤ 424 by decide)
    exact f.clear (off := 384) (k := 8) (l := 392) (n := 32) (.inr le_rfl)
      (show 392 ≤ 424 by decide) (show 424 ≤ 424 by decide)

/-- A larger cost is also a bound. -/
theorem Rests.weaken {more : Nat} (h : Rests p H sp g depth I start cost m) (le : cost ≤ more) :
    Rests p H sp g depth I start more m :=
  { h with grown := ⟨h.grown.live, by have := h.grown.room; omega⟩ }

/-- The function has marked the Taproot data and has returned nil. -/
def Marks (p : Permissions) (H : GoHeap) (sp g link o : Word) (depth : Nat) (I : Word → Prop)
    (start : Memory) (cost : Nat) (t : State) : Prop :=
  t.pc = link ∧ t.regs 2 = sp + 384 ∧ t.regs 27 = g ∧ t.regs 10 = 0 ∧
    ∃ m, Rests p H sp g depth I start cost m ∧ t.mem = storeLE 1 m (o + 64) 1

/-- The function marks the Taproot data. -/
theorem marks {first : Memory} {k more : Nat} {l : Fields}
    (code : Linked p I start (verify, btcdRV64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (verify + word k) l more s) (place : k ∈ markPlaces)
    (engine : s.regs 5 = vm) (rest : Rests p H sp g depth I start cost s.mem)
    (at_ : (0, 8, link) ∈ l) (even : link &&& ~~~1 = link)
    (read : Span (fun x => p.readable x ∧ I x) vm 440) (align : vm.toNat % 8 = 0)
    (new : Span (fun x => p.writable x ∧ I x) o 72) (newAligned : o.toNat % 8 = 0)
    (apart : DisjointRead o 72 sp 424 ∧ DisjointRead o 72 verify btcdRV64VerifyWitnessProgram.size)
    (held : readLE start (vm + 424) 8 = o) :
    CheckedArrives p s (Marks p H sp g link o depth I start cost) := by
  have f := h.locals.frame
  have cell : readLE s.mem (sp + word 0) 8 = link := h.locals.holds _ at_
  rw [show sp + word 0 = sp from BitVec.add_zero _] at cell
  refine CheckedArrives.next (from_pc h.pc (markRun (code.now f) code.1 place apart.2
    (f.held.base f.held.read) f.aligned (read.mono fun _ h => h.1) align (new.mono fun _ h => h.1)
    newAligned apart.1 h.stack engine
    ((f.read ((read.field 424 8 (by decide)).mono fun _ h => h.2)).trans held) cell even)) ?_
  rintro t ⟨pc, t2, t27, t10, mem⟩
  exact ⟨t, .refl, pc, t2, t27.trans h.thread, t10, s.mem, rest, mem⟩

/-- The scanner leaves the rest of the frame alone. -/
theorem Rests.spent {more : Nat} {heap : Memory} (h : Rests p H sp g depth I start cost m)
    (e : GoSpent H sp [(sp + word 8, 16)] more m heap) (cached : writerAssert.Cached p H heap) :
    Rests p H sp g depth I start (cost + more) heap where
  frame := e.frame h.frame fun x mem r one => by
    obtain rfl := List.mem_singleton.mp one
    exact h.frame.spare (l := 8) (n := 16) (show 24 ≤ 424 by decide) x mem
  cached := cached
  grown := h.grown.trans e.grown
  outer := (e.read (h.frame.slot (off := 384) (k := 8) (show 392 ≤ 424 by decide)) fun q one => by
    obtain rfl := List.mem_singleton.mp one
    exact h.frame.clear (off := 384) (k := 8) (l := 8) (n := 16) (.inl (by decide))
      (show 392 ≤ 424 by decide) (show 24 ≤ 424 by decide)).trans h.outer

/-- A word of the frame above the first argument slots keeps its value. -/
theorem slotAfter {fee off n : Nat} {heap : Memory}
    (f : GoFrame p H ⟨sp, depth, 424⟩ g I m m)
    (spent : GoSpent H sp [(sp + word 8, 16)] fee m heap) (low : 24 ≤ off)
    (high : off + n ≤ 424) : readLE heap (sp + word off) n = readLE m (sp + word off) n :=
  spent.read (f.slot high) fun q one => by
    obtain rfl := List.mem_singleton.mp one
    exact f.clear (l := 8) (n := 16) (.inl low) high (show 24 ≤ 424 by decide)

/-- The function continues after a call of the tokenizer functions, with the
known words of its frame. -/
theorem afterScan {wit cap len a b : Word} {k more : Nat} {first : Memory} {u : State}
    (h : InVerify p H sp g depth I start first a
      (leafed data len room k (entered link vm wit cap)) cost t)
    (pc : u.pc = b) (stack : u.regs 2 = sp) (thread : u.regs 27 = g)
    (spent : GoSpent H sp [(sp + word 8, 16)] fee t.mem u.mem)
    (rest : Rests p H sp g depth I start more u.mem) :
    InVerify p H sp g depth I start u.mem b (leafed data len room k (entered link vm wit cap)) 0
      u := by
  have f := h.locals.frame.rebase
  have base : readLE u.mem (sp + word 0) 8 = readLE t.mem (sp + word 0) 8 :=
    spent.read (f.slot (show 8 ≤ 424 by decide)) fun q one => by
      obtain rfl := List.mem_singleton.mp one
      exact f.clear (l := 8) (n := 16) (.inr (by decide)) (show 8 ≤ 424 by decide)
        (show 24 ≤ 424 by decide)
  refine ⟨pc, stack, thread, rest.frame, .refl, fun q mem => ?_, h.locals.inside, rest.cached⟩
  refine Eq.trans ?_ (h.locals.holds q mem)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact slotAfter (off := 168) (n := 8) f spent (by decide) (by decide)
  · exact slotAfter (off := 152) (n := 8) f spent (by decide) (by decide)
  · exact slotAfter (off := 224) (n := 8) f spent (by decide) (by decide)
  · exact slotAfter (off := 200) (n := 8) f spent (by decide) (by decide)
  · exact base
  · exact slotAfter (off := 392) (n := 8) f spent (by decide) (by decide)
  · exact slotAfter (off := 400) (n := 8) f spent (by decide) (by decide)
  · exact slotAfter (off := 416) (n := 8) f spent (by decide) (by decide)

/-- The function looks at the leaf version and at the opcodes of a tapscript. -/
theorem leafRuns {wit cap : Word} {k : Nat} {version : UInt8}
    (code : Linked p I start (verify, btcdRV64VerifyWitnessProgram))
    (leaf : LeafCode p lib H g I start fee) (steady : SteadyCache p lib H)
    (h : InVerify p H sp g depth I start start (verify + 2280)
      (leafed data (word script.length) room k (entered link vm wit cap)) cost s)
    (f : GoFrame p H ⟨sp, depth, 424⟩ g I start start)
    (fine : s.regs 10 = 0) (kind : UInt8.ofBitVec (s.mem (sp + 273)) = version)
    (deep : 328 ≤ depth) (even : link &&& ~~~1 = link)
    (bytes : Span (fun x => p.readable x ∧ I x) data script.length)
    (contents : ∀ i (hi : i < script.length), start (data + word i) = script[i].toBitVec)
    (size : script.length < 2 ^ 31) (fits : script.length ≤ room.toNat)
    (small : room.toNat < 2 ^ 63)
    (read : Span (fun x => p.readable x ∧ I x) vm 440) (align : vm.toNat % 8 = 0)
    (flags : readLE start vm 4 &&& 0x60000 = 0)
    (new : Span (fun x => p.writable x ∧ I x) o 72) (newAligned : o.toNat % 8 = 0)
    (apart : DisjointRead o 72 sp 424 ∧ DisjointRead o 72 verify btcdRV64VerifyWitnessProgram.size)
    (held : readLE start (vm + 424) 8 = o) (rich : cost + fee ≤ H.room start)
    (marked : ∀ t, version ≠ 0xc0 ∨ found script = true →
      Marks p H sp g link o depth I start (cost + fee) t → Served p lib post t)
    (plain : ∀ t, version = 0xc0 → found script = false →
      Rests p H sp g depth I start (cost + fee) t.mem →
      InVerify p H sp g depth I start t.mem (verify + 2520) (leafed data (word script.length)
        room k (entered link vm wit cap)) 0 t → Served p lib post t) :
    Served p lib post s := by
  have flag1 : readLE start vm 4 &&& 0x20000 = 0 := by
    generalize readLE start vm 4 = x at flags ⊢
    bv_decide
  have flag2 : readLE start vm 4 &&& 0x40000 = 0 := by
    generalize readLE start vm 4 = x at flags ⊢
    bv_decide
  have engine : Span (fun x => p.readable x ∧ I x) vm 4 := by
    have h := read.field 0 4 (by decide)
    rwa [show vm + BitVec.ofNat 64 0 = vm from BitVec.add_zero _] at h
  have rest := Rests.of f h.locals
  have byte : readLE s.mem (sp + 273) 1 = version.toBitVec.zeroExtend 64 := by
    rw [← kind]
    simp [readLE]
  by_cases tap : version = 0xc0
  swap
  · refine .block (leafUnknown (vm := vm) code h fine (fun eq => tap ?_) (by simp) engine align)
      fun t ⟨ht, mem, t5⟩ => ?_
    · rw [byte] at eq
      have := congrArg (BitVec.setWidth 8) eq
      refine UInt8.eq_of_toBitVec_eq ?_
      simpa using this
    rw [ite_eq_left flag1] at ht
    exact .block (marks (k := 2498) (link := link) code ht (by decide) t5 (by rwa [mem]) (by simp)
      even read align new newAligned apart held) fun u done => marked u (.inl tap) (by
        obtain ⟨u1, u2, u27, u10, m, r, eq⟩ := done
        exact ⟨u1, u2, u27, u10, m, r.weaken (Nat.le_add_right _ _), eq⟩)
  subst tap
  refine .block (leafScan (data := data) (len := word script.length) (room := room) code h fine
    (by rw [byte]; decide) (by simp) (by simp) (by simp))
    fun t ⟨ht, mem, t1, t10, t11, t12⟩ => ?_
  have ft := ht.locals.frame.rebase
  have parts := leaf.code I t.mem vm vm (fun _ => id) fun x mem => ht.locals.frame.same x mem
  have tables := parts.tables (data := data) (bytes := script) bytes
  have run := ScriptHash.scanRun (G := ⟨p, H, g, I, t.mem, vm, vm, 1003⟩) (lib := lib)
    (post := fun u => u.pc = verify + 2312 ∧ u.regs 2 = sp ∧ u.regs 27 = g ∧
      u.regs 10 = (if found script then 1 else 0) ∧
      GoSpent H sp [(sp + word 8, 16)] fee t.mem u.mem) (r := t.regs)
    parts.parse ⟨leaf.scan.1, leaf.scan.2.1, leaf.scan.now ht.locals.frame⟩ leaf.flags ft deep
    (show 144 ≤ 424 by decide) tables t1 (by decide) ht.stack ht.thread t10 t11 t12
    (bytes.mono fun _ h => h.2) (fun i hi => (ht.locals.frame.same _ (bytes.2 i hi).2).trans
      (contents i hi)) size fits small leaf.pay (by
        have := ht.locals.effect.grown.room
        change fee ≤ H.room t.mem
        omega) fun u a b c d e => .done ⟨a, b, c, d, e⟩
  have start_ : t = ⟨btcdRV64ScanBase, t.regs, t.mem⟩ := by
    rw [← ht.pc]
  rw [start_]
  refine (steady.served run ht.locals.cached).bind fun u ⟨⟨u1, u2, u27, u10, spent⟩, cached⟩ => ?_
  have rest2 := (Rests.of f ht.locals).spent spent cached
  have hu := afterScan ht u1 u2 u27 spent rest2
  by_cases hit : found script = true
  · rw [ite_eq_left hit] at u10
    refine RV64.Served.block (leafSuccess (vm := vm) code hu (by rw [u10]; decide) (by simp)
      engine align) fun v ⟨hv, vm_, v5⟩ => ?_
    rw [ite_eq_left flag2] at hv
    exact RV64.Served.block (marks (k := 2396) (link := link) code hv (by decide) v5 (by rwa [vm_])
      (by simp) even read align new newAligned apart held) fun w done => marked w (.inr hit) done
  rw [ite_eq_right hit] at u10
  refine RV64.Served.block (leafPlain code hu (by rw [u10]; decide) ?_) fun v ⟨hv, vm_⟩ => ?_
  · rw [show sp + 273 = sp + word 273 from rfl, slotAfter ft spent (by decide) (by decide)]
    change readLE t.mem (sp + 273) 1 = _
    rw [mem, byte]
    decide
  refine plain v rfl (by simpa using hit) (by rwa [vm_]) ?_
  rwa [vm_]

end BtcLean.Impl.ISA.RV64.WitnessTree
