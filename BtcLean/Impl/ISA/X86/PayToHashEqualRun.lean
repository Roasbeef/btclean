import BtcLean.Impl.ISA.X86.OpCheckSigAnswer
import BtcLean.Impl.ISA.X86.PayToHashCalls
import BtcLean.Impl.ISA.X86.PayToHashEqual
import BtcLean.Impl.ISA.X86.PayToHashImage
import BtcLean.Impl.ISA.X86.PayToHashItem

/-!
  # btcd's EQUAL opcode on x86-64

  Checked claims:
  * Every run with at least two items replaces the two top items by the answer
    of a comparison of their bytes, and returns nil.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.OpCheckSig (Items Pushed written)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {main vm ptr src room cap' : Word}
  {depth d fee n cap : Nat} {I : Word → Prop} {start : Memory} {s : State} {x y : List UInt8}

/-- Every run that knows its answer pushes it and returns nil. -/
theorem answer_run {sp g link : Word} {len cost : Nat} {bit : Bool}
    {first : Memory}
    (b : Stage p H Equal.layout (written vm main n) sp g depth I start first
      (Equal.saved ptr vm link len) cost s.mem)
    (run : Runs (Equal.here + 118) sp g s)
    (answer : (s.regs 0).truncate 8 = if bit then 1#8 else 0#8)
    (code : Linked p I start (Equal.here, btcdAMD64OpcodeEqual)) (user : Canonical p)
    (make : Linked p I start (btcdAMD64NewObjectBase, btcdAMD64NewObject))
    (type : Constant p I start (GoType.one.base, GoType.one.image))
    (makes : GoType.Makes p lib H d) (tables : Opcodes p I start) (deep : 8 + d ≤ depth)
    (canonical : link.toNat < 2 ^ 47)
    (items : Items p H ⟨sp, depth, Equal.layout.top⟩ I s.mem vm main n cap)
    (count : readLE s.mem (vm + 296) 8 = word n)
    (room : cost + H.charge 1 ≤ H.room first) :
    Served p lib (fun u => Runs link (sp + word 120) g u ∧ u.regs 0 = 0 ∧ u.regs 3 = 0 ∧
      Stage p H Equal.layout (written vm main n) sp g depth I start first [] (cost + H.charge 1)
        u.mem ∧
      readLE u.mem (vm + 296) 8 = word (n + 1) ∧
      Pushed p H bit (main + word (24 * n)) s.mem u.mem) s := by
  have some' : 8 ≤ depth := by omega
  have mine : (vm + 296, 8) ∈ written vm main n ∧
      (main + word (24 * n), 24) ∈ written vm main n := ⟨.head _, .tail _ (.head _)⟩
  cases bit with
  | false =>
    refine .block (Equal.falsity b.kept code run answer) fun t ⟨run, t0, t1, same⟩ => ?_
    rw [← same] at b items count
    refine .block (Equal.append b code user canonical tables run t0 t1 items count mine)
      fun u ⟨run, u0, u3, b, count, slot⟩ => .done ⟨run, u0, u3, b.weaken (by omega), count, slot⟩
  | true =>
    refine .block (Equal.truth b.kept code user some' run answer) fun t ⟨at_, t0⟩ => ?_
    refine b.kept.make makes at_ make deep (by decide) type t0
      (by have := b.effect.grown.room; change 0 + H.charge 1 ≤ _; omega)
      (of_decide_eq_true rfl) (by decide) fun u run k own fresh => ?_
    refine .block (Equal.mark k code user run own fresh.toNew)
      fun v ⟨run, v0, v1, stored, own', k⟩ => ?_
    obtain ⟨items', count'⟩ := items.kept k
    have c := b.turn k
    refine .block (Equal.append c.rebase code user canonical tables run v0 v1 items'
      (count'.trans count) mine) fun w ⟨run, w0, w3, e, count, slot⟩ => .done
        ⟨run, w0, w3, (c.join e).weaken (by change _ + (0 + H.charge 1) + 0 ≤ _; omega), count,
          u.regs 0, slot, (New.of_owned own' fresh.free).after e.effect.grown, fun i hi => ?_⟩
    have safe := own'.safe.2 i hi
    refine (e.effect.kept _ safe fun r mem => ?_).trans (stored i hi)
    rcases List.mem_append.mp mem with mem | mem
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact (items.count.miss fresh.free).flip i hi
      exact (items.slot.miss fresh.free).flip i hi
    exact c.kept.clear (.owned own') r mem i hi

/-- What opcodeEqual leaves behind when its answer is `bit`. -/
def Decided (p : Permissions) (H : GoHeap) (vm main : Word) (n : Nat) (bit : Bool) (s t : State) :
    Prop :=
  t.regs 0 = 0 ∧ t.regs 3 = 0 ∧ readLE t.mem (vm + 296) 8 = word (n + 1) ∧
    Pushed p H bit (main + word (24 * n)) s.mem t.mem ∧
    GoEffect p writerAssert H (s.regs 4) (written vm main n ++ [(s.regs 4 + 8, 40)])
      (H.charge 1) s.mem t.mem

/-- Every run of opcodeEqual replaces the two top items by the answer. -/
theorem equal_run
    (enter : GoEnter p H depth 48 btcdAMD64OpcodeEqualBase btcdAMD64OpcodeEqual I start s)
    (calls : Calls p lib H d fee) (image : Image p I start) (deep : 256 + d ≤ depth)
    (at_ : s.regs 6 = vm) (engine : Span p.readable vm 1)
    (items : Items p H ⟨s.regs 4, depth, 48⟩ I s.mem vm main n cap) (more : n + 1 < cap)
    (size : readLE s.mem (vm + 296) 8 = word (n + 2))
    (upper : ItemAt p H ⟨s.regs 4, depth, 48⟩ vm s.mem (main + word (24 * (n + 1))) ptr room x)
    (lower : ItemAt p H ⟨s.regs 4, depth, 48⟩ vm s.mem (main + word (24 * n)) src cap' y)
    (heap : H.charge 1 ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ Decided p H vm main n (x == y) s t) s := by
  have user := image.user
  have code := image.code _ (show (btcdAMD64OpcodeEqualBase, btcdAMD64OpcodeEqual) ∈ texts by
    simp [texts])
  have nip := image.code _ (show (btcdAMD64NipNBase, btcdAMD64NipN) ∈ texts by simp [texts])
  have make := image.code _ (show (btcdAMD64NewObjectBase, btcdAMD64NewObject) ∈ texts by
    simp [texts])
  have equal := image.code _ (show (btcdAMD64MemEqualBase, btcdAMD64MemEqual) ∈ texts by
    simp [texts])
  have body := image.code _ (show (btcdAMD64MemEqualBodyBase, btcdAMD64MemEqualBody) ∈ texts by
    simp [texts])
  have type := image.data _ (show (GoType.one.base, GoType.one.image) ∈ tables by simp [tables])
  have small := items.small
  have held := enter.frame.held
  have top : Equal.layout.top ≤ 112 + 48 := by decide
  have fits : 112 + (144 + d) ≤ depth := by omega
  obtain ⟨sp, down, run, b, close⟩ := Stage.place (L := Equal.layout) (d := 144 + d)
    (rs := written vm main n) enter fits (by decide)
  have items : Items p H ⟨sp, 144 + d, Equal.layout.top⟩ I s.mem vm main n cap := by
    subst down
    exact items.within (k := 112) enter.frame fits top
  have upper : ItemAt p H ⟨sp, 144 + d, Equal.layout.top⟩ vm s.mem
      (main + word (24 * (n + 1))) ptr room x := by
    subst down
    exact upper.callee (k := 112) held fits top
  have lower : ItemAt p H ⟨sp, 144 + d, Equal.layout.top⟩ vm s.mem
      (main + word (24 * n)) src cap' y := by
    subst down
    exact lower.callee (k := 112) held fits top
  have mine : (vm + 296, 8) ∈ written vm main n ∧
      (main + word (24 * n), 24) ∈ written vm main n := ⟨.head _, .tail _ (.head _)⟩
  have some' : 8 ≤ 144 + d := by omega
  refine .block (Equal.enter b.kept code user some' run at_ (user.read engine))
    fun t ⟨m, k, at1, t0, t3⟩ => ?_
  have b := b.turn k
  have ⟨items1, size1⟩ := items.kept k
  refine .block (pop_item b mine.1 at1 (by decide) nip user (by omega) (by decide) t0 t3 items1
    (j := n + 1) (by omega) (size1.trans size) (upper.kept k) (of_decide_eq_true rfl))
    fun t ⟨⟨run, u0, u3, _, u7⟩, b, items, count, still⟩ => ?_
  have upper := still _ _ _ _ (upper.kept k)
  have lower := still _ _ _ _ (lower.kept k)
  refine .block (Equal.next b.kept code user some' run u0 u3 u7) fun t ⟨m, k, at2, t0, t3⟩ => ?_
  have b := b.turn k
  have ⟨items1, size1⟩ := items.kept k
  refine .block (pop_item b mine.1 at2 (by decide) nip user (by omega) (by decide) t0 t3 items1
    (j := n) (by omega) (size1.trans count) (lower.kept k) (of_decide_eq_true rfl))
    fun t ⟨⟨run, v0, v3, _, v7⟩, b, items, count, still⟩ => ?_
  have upper := still _ _ _ _ (upper.kept k)
  have lower := still _ _ _ _ (lower.kept k)
  have left := b.effect.grown.room
  have wide : x.length < 2 ^ 63 := lt_of_le_of_lt upper.fits.1 upper.fits.2
  have wide' : y.length < 2 ^ 63 := lt_of_le_of_lt lower.fits.1 lower.fits.2
  have grown := b.effect.grown
  have finish {v : State} (run : Runs (btcdAMD64OpcodeEqualBase + 118) sp (s.regs 14) v)
      (answer : (v.regs 0).truncate 8 = if x == y then 1#8 else 0#8)
      (b : Stage p H Equal.layout (written vm main n) sp (s.regs 14) (144 + d) I start s.mem
        (Equal.saved ptr vm (readLE s.mem (s.regs 4) 8) x.length) 0 v.mem)
      (items : Items p H ⟨sp, 144 + d, Equal.layout.top⟩ I v.mem vm main n cap)
      (count : readLE v.mem (vm + 296) 8 = word n) :
      Served p lib (fun t => Back s t ∧ Decided p H vm main n (x == y) s t) v := by
    have left := b.effect.grown.room
    exact (answer_run b run answer code user make type calls.makes image.opcodes (by omega)
      enter.canonical items count (by omega)).mono fun w ⟨run, w0, w3, b', count, pushed⟩ =>
        have ⟨back, effect⟩ := close (b'.weaken (Nat.zero_add (H.charge 1)).le) run
        ⟨back, w0, w3, count, pushed.before b.effect.grown, effect⟩
  by_cases same : y.length = x.length
  · refine .block (Equal.compare b.kept code user some' run v0 (same ▸ v3) v7)
      fun w ⟨at3, w0, w3, w1⟩ => ?_
    refine b.kept.compare calls.compares at3 equal body some' (by decide) w0 w3 w1 (by omega) same
      upper.source lower.source upper.stored lower.stored fun v run answer k => ?_
    have ⟨items, size⟩ := items.kept k
    exact finish run (by simpa using answer) (b.turn k) items (size.trans count)
  · refine .block (Equal.differ b.kept code user run v3 v7 fun eq => same ?_)
      fun v ⟨run, answer, mem⟩ => ?_
    · have := congrArg BitVec.toNat eq
      simp only [word, BitVec.toNat_ofNat] at this
      omega
    rw [← mem] at b items count
    refine finish run ?_ b items count
    rw [answer, ite_eq_right]
    exact fun eq => same (congrArg List.length (eq_of_beq eq)).symm

end BtcLean.Impl.ISA.X86.PayToHash
