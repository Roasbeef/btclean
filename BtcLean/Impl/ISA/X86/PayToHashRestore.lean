import BtcLean.Impl.ISA.X86.PayToHashRedeem

/-!
  # Step restores the saved stack on x86-64

  Checked claims:
  * Step appends the redeem script to a longer list. The main stack then is the
    saved stack without the redeem script, and Step starts this script.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash.Tail

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap}
  {sp g vm main bp ra data len room old : Word} {depth d fee n cost k : Nat} {I : Word → Prop}
  {start first : Memory} {s : State} {v : View} {rs : List (Word × Nat)} {bytes : List UInt8}

/-- The list grows, and Step asks for the saved stack. -/
theorem grow_step (image : Image p I start) (calls : Calls p lib H d fee)
    (b : Stage p H layout [(vm, 440)] sp g depth I start first (links sp vm bp ra) 0 s.mem)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.fields main))
    (deep : 280 + d ≤ depth) (run : Runs (here + 655) sp g s) (r0 : s.regs 0 = 0)
    (list : v.count = word 2 ∧ v.limit = word 2)
    (place : Source p H ⟨sp, depth, layout.top⟩ first v.list 48)
    (apart : DisjointRead vm 440 v.list 48)
    (saved : v.saved = (old, word (n + 1), word (n + 1))) (few : n < 1000)
    (r : Redeem p H ⟨sp, depth, layout.top⟩ s.mem vm main old data room n bytes)
    (heap : H.charge 96 ≤ H.room first) :
    Served p lib (fun u => ∃ m new,
      Stage p H layout [(vm, 440)] sp g depth I start first (links sp vm bp ra) (H.charge 96) m ∧
      Engine p H ⟨sp, depth, layout.top⟩ I m vm main
        (({ v with list := new, count := 3, limit := 4 } : View).fields main) ∧
      Enters btcdAMD64SetStackBase (here + 997) sp g m u ∧
      (u.regs 0 = vm + 288 ∧ u.regs 3 = old ∧ u.regs 1 = word n) ∧
      SliceAt m (new + 48) data (word bytes.length) room ∧ New p H new 96 first m ∧
      new.toNat % 8 = 0) s := by
  have user := image.user
  have code := image.code (here, btcdAMD64EngineStep) (by simp [texts])
  have grow := image.code (btcdAMD64GrowSliceBase, btcdAMD64GrowSlice) (by simp [texts])
  have type := image.data (GoElement.bytes.base, GoElement.bytes.image) (by simp [tables])
  refine .block (parse_step image b e (by omega) run r0 list saved few r)
    fun t ⟨m, b, e, at_, t0, size, t6⟩ => ?_
  have left := b.effect.grown.room
  refine grow_call calls.grows b.kept at_ grow (by omega) (by decide) type t0 size t6
    (b.far place (.single apart)).1 (by omega) (of_decide_eq_true rfl) (by decide)
    fun u run k u3 u1 own new even _ => ?_
  have gap := new.clear (.owned e.own)
  have fresh := new.before b.effect.grown
  have b := b.turn k
  refine .block (append b (e.kept k) (.head _) code user image.opcodes (by omega) run rfl u3 u1 own
    fresh.free gap saved (by omega)) fun w ⟨m, b', e, at_, args, header, own⟩ =>
    .done ⟨m, u.regs 0, by simpa using b', e, at_, args, header, .of_owned own fresh.free, even⟩

/-- The selected script starts. -/
theorem begin_step (image : Image p I start)
    (b : Stage p H layout [(vm, 440)] sp g depth I start first (links sp vm bp ra) cost s.mem)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.fields main))
    (deep : 128 ≤ depth) (run : Runs (here + 1220) sp g s) (r2 : s.regs 2 = vm)
    (index : v.index = word k) (count : v.count = word n) (more : k < n) (small : n < 2 ^ 31)
    (slot : Source p H ⟨sp, depth, layout.top⟩ s.mem (v.list + word (24 * k)) 24)
    (header : SliceAt s.mem (v.list + word (24 * k)) data len room)
    (apart : DisjointRead vm 440 (v.list + word (24 * k)) 24) (some' : len ≠ 0) :
    CheckedArrives p s fun u => Runs (here + 1765) sp g u ∧
      Stage p H layout [(vm, 440)] sp g depth I start first (links sp vm bp ra) cost u.mem ∧
      Engine p H ⟨sp, depth, layout.top⟩ I u.mem vm main (({ v with
        separator := 0, script := (data, len, room), offset := 0, seen := 0xffffffff } :
        View).fields main) := by
  have user := image.user
  have code := image.code (here, btcdAMD64EngineStep) (by simp [texts])
  refine arrives_bind (select b e (.head _) code user run r2 index count more small slot header
    apart some') fun t3 ⟨run, ⟨r2, r0, r1, r8, r9, r6⟩, c, e⟩ => ?_
  exact install c e (.head _) code user image.opcodes deep run ⟨r2, r0, r1⟩ ⟨r8, r9, r6⟩

/-- Step replaces the main stack by the saved one, without its top item. -/
theorem restore_step (image : Image p I start) {m : Memory}
    (b : Stage p H layout (engineWrites vm main) sp g depth I start first (links sp vm bp ra) cost
      m)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I m vm main (v.fields main))
    (deep : 320 ≤ depth) (at_ : Enters btcdAMD64SetStackBase (here + 997) sp g m s)
    (args : s.regs 0 = vm + 288 ∧ s.regs 3 = old ∧ s.regs 1 = word n)
    (few : n ≤ 1000) (items : v.items = k + 1) (some' : k < 1000)
    (copy : Source p H ⟨sp, depth, layout.top⟩ m old (24 * n))
    (engine : DisjointRead vm 440 old (24 * n)) (table : DisjointRead main (24 * 1003) old
      (24 * n)) :
    CheckedArrives p s fun u => Runs (here + 1220) sp g u ∧ u.regs 2 = vm ∧
      Stage p H layout (engineWrites vm main) sp g depth I start first (links sp vm bp ra) cost
        u.mem ∧
      Engine p H ⟨sp, depth, layout.top⟩ I u.mem vm main
        (({ v with items := n } : View).fields main) ∧
      ∀ x, x < n → Copied u.mem m main old x := by
  have user := image.user
  have code := image.code (here, btcdAMD64EngineStep) (by simp [texts])
  have set := image.code (Set.here, btcdAMD64SetStack) (by simp [texts])
  have drop := image.code (Drop.here, btcdAMD64DropN) (by simp [texts])
  have nip := image.code (btcdAMD64NipNBase, btcdAMD64NipN) (by simp [texts])
  have inner : 8 + 312 ≤ depth := by omega
  have tall : 40 ≤ 8 + layout.top := by decide
  have inside := e.enter b.kept at_ inner tall
  refine arrives_bind (set_run (size := 24 * 1003) (cap := 1003) (old := k)
    (at_.enter b.kept.frame set inner tall (by decide)) set drop nip user image.opcodes le_rfl
    args.1 args.2.1 args.2.2 {
      items := inside.items (by field_mem) (by field_mem) (by decide)
      table := inside.table
      wide := ⟨by omega, by omega⟩
      source := b.kept.passes at_ inner tall copy
      engine := inside.apart
      far := ⟨engine, table⟩ }
    ((field% inside 296 8 (word v.items)).trans (by rw [items])) (by omega) (by omega))
    fun u ⟨back, count, copies, effect⟩ => ?_
  have same := ((b.rebase.turn (b.kept.entered at_ (by omega))).far copy fun r mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact engine
    exact table).2
  have ⟨effect, c⟩ := b.settle at_ (by omega) effect (fun q mem => ?_) (fun q mem => ?_)
    (of_decide_eq_true rfl) (by decide)
  · have e := e.resized (n := 32) (F := ({ v with items := n } : View).fields main) b.kept effect
      count (by decide) rfl rfl
    refine arrives_mono (resume c code user (at_.back back)) fun w ⟨run, r2, mem⟩ => ?_
    rw [mem]
    exact ⟨run, r2, c, e, fun x lt => Copied.from same (by omega) (copies x lt)⟩
  · simp only [setWrites, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨_, .head _, 296, rfl, by dsimp only; decide⟩
    exact ⟨_, .tail _ (.head _), .refl _⟩
  simp only [setWrites, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact part_owned e.own 296 8 (by decide)
  exact e.table

end BtcLean.Impl.ISA.X86.PayToHash.Tail
