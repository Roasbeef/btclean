import BtcLean.Impl.ISA.X86.PayToHashFar
import BtcLean.Impl.ISA.X86.PayToHashInstall

/-!
  # The end of the unlocking script in Step on x86-64

  Checked claims:
  * After the last opcode of the unlocking script, Step saves a copy of the
    stack and starts the locking script.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash.Tail

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap}
  {L : Layout} {l : Fields} {sp g vm main bp ra data len room : Word} {depth d fee n cost i : Nat}
  {I : Word → Prop}
  {start first : Memory} {s : State} {v : View} {rs : List (Word × Nat)}

/-- Step empties the alternate stack. The call fails, because the stack is
empty already, and Step ignores that. -/
theorem close_run (F : Held L vm l) (image : Image p I start) (calls : Calls p lib H d fee)
    (b : Stage p H L rs sp g depth I start first l cost s.mem)
    (e : Engine p H ⟨sp, depth, L.top⟩ I s.mem vm main (v.fields main))
    (mine : ∀ r ∈ movedWords vm, r ∈ rs) (deep : 128 + d ≤ depth) (run : Runs (here + 331) sp g s)
    (r0 : s.regs 0 = 0) (few : v.items ≤ 1000)
    (last : v.script.2.1 = word n ∧ v.offset = word n)
    (heap : cost + H.charge 24 ≤ H.room first) :
    Served p lib (fun u => Runs (here + 453) sp g u ∧
      Stage p H L rs sp g depth I start first l (cost + H.charge 24)
        u.mem ∧
      Engine p H ⟨sp, depth, L.top⟩ I u.mem vm main
        (({ v with ordinal := v.ordinal + 1 } : View).fields main)) s := by
  have code := image.code (here, btcdAMD64EngineStep) (by simp [texts])
  have drop := image.code (Drop.here, btcdAMD64DropN) (by simp [texts])
  refine .block (close F b e mine code image.user (by omega) run r0 few last)
    fun t ⟨m, b, e, at_, _, t3⟩ => ?_
  have hidden := at_.hidden b.kept.frame (by omega)
  have left := b.effect.grown.room
  have now := hidden.grown.room
  refine (dropZero_run (at_.enter b.kept.frame drop (d := 64 + d) (by omega)
    (by have := F.top; omega) (by decide)) calls image le_rfl t3 (by omega)).bind fun u
    ⟨back, effect⟩ => ?_
  have k := b.kept.called at_ (by omega) effect (F.away (by decide)) (F.under (by decide))
  rw [Nat.zero_add] at k
  exact .done ⟨at_.back back, b.turn k, e.kept k⟩

/-- After the first script, Step copies the headers of the stack. -/
theorem copy_run (F : Held L vm l) (image : Image p I start) (calls : Calls p lib H d fee)
    (b : Stage p H L (movedWords vm) sp g depth I start first l cost s.mem)
    (e : Engine p H ⟨sp, depth, L.top⟩ I s.mem vm main (v.fields main))
    (deep : 128 + d ≤ depth) (run : Runs (here + 453) sp g s) (few : v.items ≤ 1000)
    (index : v.index = 0) (table : Source p H ⟨sp, depth, L.top⟩ first main (24 * 1003))
    (heap : cost + H.charge (24 * v.items) ≤ H.room first) :
    Served p lib (fun u => Runs (here + 1220) sp g u ∧ u.regs 2 = vm ∧ ∃ copy,
      Stage p H L (movedWords vm) sp g depth I start first l
        (cost + H.charge (24 * v.items)) u.mem ∧
      Engine p H ⟨sp, depth, L.top⟩ I u.mem vm main (({ v with
        ordinal := 0, counted := 0, index := 1,
        saved := (copy, word v.items, word v.items) } : View).fields main) ∧
      GoOwned p H ⟨sp, depth, L.top⟩ I copy (24 * v.items) u.mem ∧
      (New p H copy (24 * v.items) first u.mem ∧ copy.toNat % 8 = 0) ∧
      ∀ x, x < v.items → Copied u.mem first copy main x) s := by
  have user := image.user
  have code := image.code (here, btcdAMD64EngineStep) (by simp [texts])
  have get := image.code (Get.here, btcdAMD64GetStack) (by simp [texts])
  have inner : 8 + (48 + d) ≤ depth := by omega
  have tall : 16 ≤ 8 + L.top := by have := F.top; omega
  have wide : 24 * v.items ≤ 24 * 1003 := by omega
  refine .block (save F b e (fun _ mem => mem) code user (by omega) run index) fun t
      ⟨m, b, e, at_, t0⟩ => ?_
  have hidden := at_.hidden b.kept.frame (by omega)
  have bt := b.turn (b.kept.entered at_ (by omega))
  have left := bt.effect.grown.room
  have same := (bt.far table (moved_clear e.apart.flip)).2
  have inside := e.enter b.kept at_ inner tall
  have low : vm + 288 + 8 = vm + 296 := BitVec.add_assoc _ _ _
  refine (get_run (main := main) (n := v.items) (at_.enter b.kept.frame get inner tall
    (by decide)) calls image le_rfl t0 ((inside.whole.1.field 288 1 (by decide))) (by omega)
    ⟨low ▸ inside.source 296 8 (by decide), low ▸ field% inside 296 8 (word v.items)⟩
    ⟨inside.source 288 8 (by decide), field% inside 288 8 (main)⟩
    (source_front (.owned inside.table) wide) (by omega)).bind
    fun u ⟨back, ⟨u3, u1⟩, new, even, copies, effect⟩ => ?_
  change Served p lib _ u
  have gap := new.clear ⟨e.whole.1, e.whole.2.1.mono fun _ s => s.grown hidden.grown, e.whole.2.2⟩
  have k := b.kept.called at_ (by omega) effect (F.away (by decide)) (F.under (by decide))
  rw [Nat.zero_add] at k
  have b := b.turn k
  have e := e.kept k
  have own := new.owned bt.kept.frame
  have new := new.before bt.effect.grown
  have copies (x : Nat) (lt : x < v.items) := Copied.from same (by omega) (copies x lt)
  refine .block (keep F b.rebase e (fun _ mem => mem) code user image.opcodes (at_.back back) rfl u3
      u1)
    fun t2 ⟨run, r2, c, e⟩ => ?_
  have still := (c.far (.owned own) (moved_clear gap)).2
  exact .done ⟨run, r2, u.regs 0, by simpa using b.join c, e, own.after c.effect.grown,
    ⟨new.after c.effect.grown, even⟩, fun x lt => Copied.stays still (by omega) (copies x lt)⟩

/-- Step copies the headers of the stack and starts the locking script. -/
theorem save_run (image : Image p I start) (calls : Calls p lib H d fee)
    (b : Stage p H layout (movedWords vm) sp g depth I start first (links sp vm bp ra) cost s.mem)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.fields main))
    (deep : 128 + d ≤ depth) (run : Runs (here + 453) sp g s) (few : v.items ≤ 1000)
    (index : v.index = 0) (count : v.count = 2)
    (list : Source p H ⟨sp, depth, layout.top⟩ first v.list 48)
    (header : SliceAt first (v.list + word (24 * 1)) data len room)
    (apart : Clear (movedWords vm) v.list 48) (some' : len ≠ 0)
    (table : Source p H ⟨sp, depth, layout.top⟩ first main (24 * 1003))
    (own : GoOwned p H ⟨sp, depth, layout.top⟩ I vm 440 first)
    (heap : cost + H.charge (24 * v.items) ≤ H.room first) :
    Served p lib (fun u => Runs (here + 1765) sp g u ∧ ∃ copy,
      Stage p H layout (movedWords vm) sp g depth I start first (links sp vm bp ra)
        (cost + H.charge (24 * v.items)) u.mem ∧
      Engine p H ⟨sp, depth, layout.top⟩ I u.mem vm main (({ v with
        ordinal := 0, counted := 0, index := 1, separator := 0,
        saved := (copy, word v.items, word v.items), script := (data, len, room), offset := 0,
        seen := 0xffffffff, fault := 0 } : View).fields main) ∧
      New p H copy (24 * v.items) first u.mem ∧
      ∀ x, x < v.items → Copied u.mem first copy main x) s := by
  have user := image.user
  have code := image.code (here, btcdAMD64EngineStep) (by simp [texts])
  refine (copy_run held_links image calls b e deep run few index table heap).bind
    fun t ⟨run, r2, copy, b, e, fresh, ⟨new, -⟩, copies⟩ => ?_
  change Served p lib _ t
  have ⟨place, now⟩ := b.far list apart
  have c : Stage p H layout (movedWords vm) sp g depth I start t.mem (links sp vm bp ra) 0 t.mem :=
    ⟨b.kept, .refl⟩
  refine .block (select (i := 1) (n := 2) c e (fun _ mem => mem) code user run r2 rfl count
    (by decide) (by decide) (part_source place 24 24 (by decide)) (now.header (by decide) header)
    (fun r mem => (apart r mem).field 24 24 (by decide)) some')
    fun t3 ⟨run, ⟨r2, r0, r1, r8, r9, r6⟩, c, e⟩ => ?_
  refine .block (install c e (fun _ mem => mem) (own.after b.effect.grown) code user image.opcodes
    (by omega) run ⟨r2, r0, r1⟩ ⟨r8, r9, r6⟩) fun t4 ⟨run, c, e⟩ => ?_
  have still := (c.far (.owned fresh) (moved_clear (new.clear (.owned own)))).2
  exact .done ⟨run, copy, by simpa using b.join c, e, new.after c.effect.grown,
    fun x lt => Copied.stays still (by omega) (copies x lt)⟩

end BtcLean.Impl.ISA.X86.PayToHash.Tail
