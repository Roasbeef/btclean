import BtcLean.Impl.ISA.X86.PayToHashRestore

/-!
  # The two outcomes at the end of the locking script on x86-64

  Checked claims:
  * If the Boolean on top of the stack is true, Step starts the redeem script on
    the saved stack.
  * If it is false, Step has the error of CheckErrorCondition.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash.Tail

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap}
  {sp g vm main bp ra data len room old ptr cap : Word} {depth d fee n cost k i : Nat}
  {I : Word → Prop} {start first m : Memory} {s : State} {v : View} {rs : List (Word × Nat)}
  {bytes : List UInt8} {bit : Bool}

/-- Steps that write only the engine keep the saved stack. -/
theorem Redeem.past (r : Redeem p H ⟨sp, depth, layout.top⟩ first vm main old data room n bytes)
    (b : Stage p H layout [(vm, 440)] sp g depth I start first (links sp vm bp ra) cost m) :
    Redeem p H ⟨sp, depth, layout.top⟩ m vm main old data room n bytes :=
  have ⟨copy, same⟩ := b.far r.copy (.single r.engine)
  { r with
    copy := copy
    header := same.header (by omega) r.header
    script := (b.far r.script (.single r.apart)).1
    stored := b.string r.script (.single r.apart) r.stored }

/-- What Step costs at the end of the locking script. -/
abbrev switchCost (H : GoHeap) : Nat := H.charge 24 + H.charge 24 + H.charge 96

/-- The end of the locking script. -/
theorem second_run (image : Image p I start) (calls : Calls p lib H d fee)
    (f : Kept p H layout sp g depth I start s.mem (links sp vm bp ra) 0 s.mem)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.fields main))
    (deep : 320 + d ≤ depth) (run : Runs (here + 331) sp g s) (r0 : s.regs 0 = 0)
    (last : v.script.2.1 = word i ∧ v.offset = word i) (index : v.index = 1)
    (list : v.count = word 2 ∧ v.limit = word 2) (clean : v.flags.getLsbD 5 = false)
    (place : Source p H ⟨sp, depth, layout.top⟩ s.mem v.list 48)
    (apart : DisjointRead vm 440 v.list 48)
    (items : v.items = k + 2) (some' : k < 998)
    (top : ItemAt p H ⟨sp, depth, layout.top⟩ vm s.mem (main + word (24 * (k + 1))) ptr cap
      (Bool.item bit)) (far : DisjointRead vm 440 ptr (Bool.item bit).length)
    (saved : v.saved = (old, word (n + 1), word (n + 1))) (few : n < 1000)
    (r : Redeem p H ⟨sp, depth, layout.top⟩ s.mem vm main old data room n bytes)
    (heap : switchCost H ≤ H.room s.mem) :
    Served p lib (fun u => (bit = false ∧ Runs (here + 655) sp g u ∧
        u.regs 0 = btcdAMD64ErrorITabBase ∧
        Stage p H layout [(vm, 440)] sp g depth I start s.mem (links sp vm bp ra)
          (H.charge 24 + H.charge 24) u.mem) ∨
      bit = true ∧ Runs (here + 1765) sp g u ∧ ∃ new,
        Stage p H layout (engineWrites vm main) sp g depth I start s.mem (links sp vm bp ra)
          (switchCost H) u.mem ∧
        Engine p H ⟨sp, depth, layout.top⟩ I u.mem vm main (({ v with
          ordinal := 0, counted := 0, index := 2, items := n, list := new, count := 3, limit := 4,
          separator := 0, script := (data, word bytes.length, room), offset := 0,
          seen := 0xffffffff } : View).fields main) ∧
        (New p H new 96 s.mem u.mem ∧ new.toNat % 8 = 0) ∧
        SliceAt u.mem (new + 48) data (word bytes.length) room ∧
        ∀ x, x < n → Copied u.mem s.mem main old x) s := by
  have b : Stage p H layout [(vm, 440)] sp g depth I start s.mem (links sp vm bp ra) 0 s.mem :=
    ⟨f, .refl⟩
  have enough : H.charge 24 + H.charge 24 + H.charge 96 ≤ H.room s.mem := heap
  refine (close_run image calls b e (.head _) (by omega) run r0 (by omega) last (by omega)).bind
    fun t ⟨run, b, e⟩ => ?_
  change Served p lib _ t
  have slot : DisjointRead vm 440 (main + word (24 * (k + 1))) 24 :=
    e.apart.flip.field (24 * (k + 1)) 24 (by omega)
  refine (judge_run image calls b e (.head _) (by omega) run index list.1 clean items (by omega)
    (top.past b slot far) far (by omega)).bind fun t ⟨run, t0, b, e⟩ => ?_
  change Served p lib _ t
  cases bit
  · exact .done (.inl ⟨rfl, run, t0, by simpa using b⟩)
  have left := b.effect.grown.room
  have e0 := e
  refine (grow_step image calls ⟨b.kept, .refl⟩ e (by omega) run t0 list (b.far place
    (.single apart)).1 apart saved few (r.past b) (by omega)).bind
    fun u ⟨m, new, c, e, at_, args, header, fresh, even⟩ => ?_
  change Served p lib _ u
  have r2 := (r.past b).past c
  have own := fresh.owned b.kept.frame
  have gap := fresh.clear (.owned e0.own)
  have away := fresh.clear (.owned e0.table)
  have both : Clear (engineWrites vm main) new 96 := fun q mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact gap
    exact away
  have wide {c : Nat} {m1 m2 : Memory}
      (h : Stage p H layout [(vm, 440)] sp g depth I start m1 (links sp vm bp ra) c m2) :
      Stage p H layout (engineWrites vm main) sp g depth I start m1 (links sp vm bp ra) c m2 :=
    h.widen fun q mem => by rw [List.mem_singleton.mp mem]; exact .head _
  refine .block (restore_step image (wide c.rebase) e (by omega) at_ args (by omega) rfl (by omega)
    (source_front r2.copy (by omega)) (fun i hi => r2.engine i (by omega))
    fun i hi => r2.table i (by omega)) fun w ⟨run, w2, q, e, copies⟩ => ?_
  have ⟨near, same⟩ := q.far (.owned own) both
  have some'' : word bytes.length ≠ 0 := by
    have := r.small
    intro zero
    have := congrArg BitVec.toNat zero
    simp only [word, BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat] at this
    omega
  have e2 := e
  have head := same.header (k := 2) (by decide) header
  refine .block (begin_step (k := 2) (n := 3) image ⟨q.kept, .refl⟩ e (by omega) run w2 rfl rfl
    (by decide) (by decide) (part_source near 48 24 (by decide)) head
    (gap.field 48 24 (by decide)) some'') fun x ⟨run, z, e⟩ => ?_
  have main_ := (z.far (.owned e2.table) (.single e2.apart.flip)).2
  have olds := ((b.join (cost := _) c).far r.copy (.single r.engine)).2
  have news := (z.far (.owned (own.after q.effect.grown)) (.single gap)).2
  have all := ((wide b).join (wide c)).join (q.join (wide z))
  exact .done (.inr ⟨rfl, run, new, all.weaken (by unfold switchCost; omega), e,
    ⟨(fresh.before b.effect.grown).after (q.join (wide z)).effect.grown, even⟩, news.header (k := 2)
    (by decide) head, fun x lt => Copied.from olds (by omega) (Copied.stays main_ (by omega)
    (copies x lt))⟩)

end BtcLean.Impl.ISA.X86.PayToHash.Tail
