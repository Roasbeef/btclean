import BtcLean.Impl.ISA.RV64.Chain.Connect.DisposeSite
import BtcLean.Impl.ISA.RV64.Chain.NameRegs
import BtcLean.Impl.ISA.RV64.Chain.RowWords
import BtcLean.Impl.ISA.RV64.Chain.ScriptSizes

/-!
# The end of the undo data

Checked claims:

* `disposeScript`, `disposeScripts`: the loop over the coins of a transaction.
* `disposeEntry`, `disposeEntries`: the loop over the transactions.
* `leads_undoDispose`: the destructor returns only the blocks of the undo data.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {r u w : Nat → Word}
  {cell a d : Word} {room i j n : Nat} {rows : List (Word × List (Coin × Word))}
  {gone : List (Word × Nat)} {m heap out : Memory}

/-- The destructor is at the coin `j` of the entry `i`. -/
def DisposeCoin (p : Permissions) (H : Heap (Data p)) (cell : Word) (r : Nat → Word) (a : Word)
    (rows : List (Word × List (Coin × Word))) (m : Memory) (i : Nat) (lt : i < rows.length)
    (j : Nat) (u : Nat → Word) (heap : Memory) : Prop :=
  u 8 = rows[i].1 + BitVec.ofNat 64 (48 * j) ∧
    u 9 = rows[i].1 + BitVec.ofNat 64 (48 * rows[i].2.length) ∧
      DisposeState p H cell r a rows.length m
        (undoOwn (rows.take i) ++ rowBlocks ((entryScripts rows[i]).take j)) i u heap

/-- The returned blocks are apart from the coins and from the next script, and they are not empty. -/
theorem DisposeSite.coin_apart (site : DisposeSite p lib H cell r a room rows m)
    (lt : i < rows.length) (more : j < (entryScripts rows[i]).length) :
    ∀ g ∈ undoOwn (rows.take i) ++ rowBlocks ((entryScripts rows[i]).take j),
      Apart g (rows[i].1, 48 * rows[i].2.length) ∧
        ∀ x ∈ scriptBlock (entryScripts rows[i])[j].1 (entryScripts rows[i])[j].2, Apart g x := by
  have gaps := (site.entries i lt).2.gaps
  unfold undoRanges at gaps
  rw [undoBlocks_eq] at gaps
  intro g mem
  rcases List.mem_append.mp mem with mem | mem
  · have off := site.gone_apart lt (Nat.le_refl i) g mem
    refine ⟨off _ (.head _), fun x inside => off x (.tail _ ?_)⟩
    rw [undoBlocks_eq]
    exact List.mem_flatMap.mpr ⟨_, List.getElem_mem more, inside⟩
  · exact rowBlocks_apart gaps more g mem

/-- The word with the size of a script in a block, for a comparison without signs. -/
theorem toNat_sext_long {n : Nat} (long : 28 < n) (small : n < 2 ^ 32) :
    28 < (((BitVec.ofNat 64 n).setWidth 32).signExtend 64).toNat := by
  have one : 28#64 < BitVec.ofNat 64 n := by
    rw [BitVec.lt_def, toNat_small (a := n) (by omega)]
    exact long
  have two : BitVec.ofNat 64 n < 0x100000000#64 := by
    rw [BitVec.lt_def, toNat_small (a := n) (by omega)]
    exact small
  generalize BitVec.ofNat 64 n = x at *
  exact BitVec.lt_def.mp (by bv_decide : 28#64 < (x.setWidth 32).signExtend 64)

set_option maxRecDepth 65536 in
/-- The script of one of `k` coins at `b`. -/
theorem disposeOne {b : Word} {k : Nat} (site : DisposeSite p lib H cell r a room rows m)
    (lt : i < rows.length) (more : j < k) (u8 : u 8 = b + BitVec.ofNat 64 (48 * j))
    (u9 : u 9 = b + BitVec.ofNat 64 (48 * k))
    (now : DisposeState p H cell r a rows.length m gone i u heap)
    (own : Owned p.readable p.writable 8 (b, 48 * k)) (wrap : b.toNat + 48 * k < 2 ^ 64)
    (held : ScriptHeld H (b + BitVec.ofNat 64 (48 * j + 8)) d n m)
    (apart : ∀ g ∈ gone, Apart g (b, 48 * k) ∧ ∀ x ∈ scriptBlock d n, Apart g x)
    (off : Apart (disposeStack r) (b, 48 * k))
    (blocks : ∀ x ∈ scriptBlock d n, Apart x (disposeStack r)) :
    Leads p lib ⟨coreRV64UndoDisposeBase + 72#64, u, heap⟩ fun out =>
      (out.regs 8 = b + BitVec.ofNat 64 (48 * (j + 1)) ∧
          out.regs 9 = b + BitVec.ofNat 64 (48 * k) ∧
            DisposeState p H cell r a rows.length m (gone ++ scriptBlock d n) i out.regs out.mem) ∧
        (j + 1 < k ∧ out.pc = coreRV64UndoDisposeBase + 72#64 ∨
          j + 1 = k ∧ out.pc = coreRV64UndoDisposeBase + 96#64) := by
  have part : Part (b + BitVec.ofNat 64 (48 * j + 8), 32) (b, 48 * k) := part_slice (by omega)
  have size := held.size_now now.since (fun g mem => (apart g mem).1.mono_right part)
    (by simpa using off.mono_right part)
  have code' := site.code.frozen now.same .undoDispose
  have u2 := now.u2
  have u18 := now.u18 (by omega)
  obtain ⟨next, last⟩ := row_next (s := 48) (b := b) (by decide) (by omega) more
  rw [← u8] at next
  rw [← u9] at last
  have at_ : b + BitVec.ofNat 64 (48 * j + 8) = u 8 + 8#64 := by
    rw [u8, BitVec.add_assoc, BitVec.ofNat_add]
  have object : Owned p.readable p.writable 8 (u 8, 48) := by
    rw [u8]
    refine ⟨⟨?_, own.read.field (48 * j) 48 (by omega)⟩, own.write.field (48 * j) 48 (by omega)⟩
    have := own.aligned
    dsimp only at this ⊢
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [at_] at size part held
  rw [BitVec.add_assoc, show 8#64 + 28#64 = 36#64 from rfl] at size
  have small := held.small
  generalize place : u 8 = c at *
  generalize stop : u 9 = e at *
  rw [← u9]
  rcases Nat.lt_or_ge 28 n with long | short
  · have ptr := held.block_now now.since long (fun g mem => (apart g mem).1.mono_right part)
      (by simpa using off.mono_right part) (fun g mem => (apart g mem).2 _
        (mem_block.mpr ⟨long, rfl⟩)) now.sizes
    rw [ite_eq_right (by omega)] at size
    rv_run code'
    have more := toNat_sext_long (n := n + 29) (by omega) small
    refine leads_branch (fun yes => absurd yes (Nat.not_le.mpr more)) fun _ => ?_
    obtain ⟨pointer, nonzero, live⟩ := ptr
    obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := site.host.frozen now.same
    rv_run code'
    refine name_regs fun w regs' => ?_
    have w1 : w 1 = coreRV64UndoDisposeBase + 92#64 := by subst regs'; rfl
    have w2 : w 2 = r 2 - 80#64 := by subst regs'; rv_fact
    have w8 : w 8 = c + 48#64 := by subst regs'; rv_fact
    have w9 : w 9 = e := by subst regs'; rv_fact
    have w10 : w 10 = d := by subst regs'; rv_fact
    replace now := now.turn (w := w) (by
      subst regs'
      rv_keeps)
    clear regs' u18 u2
    have below : w 2 - 4096#64 = r 2 - 4176#64 := by rw [w2, BitVec.sub_sub]; rfl
    have call := leads_free (r := w) (n := n) site.cover (by rw [w1]; decide)
      (by have := site.stack; rw [below]; region) (w10 ▸ live)
    refine leads_handed call keep ?_
    rw [w1, w10, below]
    rintro q out top saved - release still
    have block : scriptBlock d n = [(d, n)] := ite_eq_right (by omega)
    rw [block] at blocks
    replace now := now.freed site.host.guardFixed site.taken (by omega) release still
      (blocks _ (.head _)) (w := q) (by rv_keeps)
    rw [block]
    have code' := site.code.frozen now.same .undoDispose
    have q8 : q 8 = c + 48#64 := (saved 8 (by decide)).trans w8
    have q9 : q 9 = e := (saved 9 (by decide)).trans w9
    clear w1 w2 w8 w9 w10 call below top saved release still
    rv_run code'
    refine leads_branch (fun yes => ?_) fun no => ?_
    · rw [next] at yes
      exact .done ⟨⟨by rw [← next]; rv_fact, by rv_fact, now⟩, .inr ⟨last.mp yes, rfl⟩⟩
    · rw [next] at no
      refine .done ⟨⟨by rw [← next]; rv_fact, by rv_fact, now⟩, .inl ⟨?_, rfl⟩⟩
      have := mt last.mpr no
      omega
  · rw [ite_eq_left short] at size
    rv_run code'
    rw [sext_word (by omega), toNat_small (by omega)]
    refine leads_branch (fun _ => ?_) fun no => absurd short no
    rv_run code'
    have none : scriptBlock d n = [] := ite_eq_left short
    refine leads_branch (fun yes => ?_) fun no => ?_
    · rw [next] at yes
      refine .done ⟨⟨by rw [← next]; rv_fact, by rv_fact, ?_⟩, .inr ⟨last.mp yes, rfl⟩⟩
      rw [none, List.append_nil]
      exact now.turn (by clear u2 u18; rv_keeps)
    · rw [next] at no
      refine .done ⟨⟨by rw [← next]; rv_fact, by rv_fact, ?_⟩, .inl ⟨?_, rfl⟩⟩
      · rw [none, List.append_nil]
        exact now.turn (by clear u2 u18; rv_keeps)
      · have := mt last.mpr no
        omega

/-- The script of one coin. -/
theorem disposeScript (site : DisposeSite p lib H cell r a room rows m) (lt : i < rows.length)
    (more : j < rows[i].2.length) (now : DisposeCoin p H cell r a rows m i lt j u heap) :
    Leads p lib ⟨coreRV64UndoDisposeBase + 72#64, u, heap⟩ fun out =>
      DisposeCoin p H cell r a rows m i lt (j + 1) out.regs out.mem ∧
        (j + 1 < rows[i].2.length ∧ out.pc = coreRV64UndoDisposeBase + 72#64 ∨
          j + 1 = rows[i].2.length ∧ out.pc = coreRV64UndoDisposeBase + 96#64) := by
  obtain ⟨u8, u9, now⟩ := now
  have more' : j < (entryScripts rows[i]).length := by simpa using more
  have entry := (site.entries i lt).2
  have mem : (rows[i].1, 48 * rows[i].2.length) ∈ undoOwn rows := entry_mem lt (.head _)
  have blocks : ∀ x ∈ scriptBlock (entryScripts rows[i])[j].1 (entryScripts rows[i])[j].2,
      Apart x (disposeStack r) := fun x inside => (site.off x (.tail _ (entry_mem lt (.tail _ (by
    rw [undoBlocks_eq]
    exact List.mem_flatMap.mpr ⟨_, List.getElem_mem more', inside⟩))))).1
  have one := disposeOne site lt more u8 u9 now entry.own entry.wrap (entry.scripts j more')
    (site.coin_apart lt more') (site.off _ (.tail _ mem)).1.symm blocks
  unfold DisposeCoin
  rw [rowBlocks_take more', ← List.append_assoc]
  exact one

/-- The scripts of the other coins. -/
theorem disposeScripts (site : DisposeSite p lib H cell r a room rows m) (lt : i < rows.length) :
    ∀ left j u heap, j + left + 1 = rows[i].2.length →
      DisposeCoin p H cell r a rows m i lt j u heap →
        Leads p lib ⟨coreRV64UndoDisposeBase + 72#64, u, heap⟩ fun out =>
          out.pc = coreRV64UndoDisposeBase + 96#64 ∧
            DisposeCoin p H cell r a rows m i lt rows[i].2.length out.regs out.mem := by
  intro left
  induction left with
  | zero =>
    intro j u heap all now
    refine (disposeScript site lt (by omega) now).mono ?_
    rintro out ⟨next, ⟨more, -⟩ | ⟨last, at_⟩⟩
    · omega
    · exact ⟨at_, last ▸ next⟩
  | succ left ih =>
    intro j u heap all now
    refine (disposeScript site lt (by omega) now).bind ?_
    rintro ⟨pc, w, out⟩ ⟨next, ⟨-, rfl⟩ | ⟨last, -⟩⟩
    · exact ih (j + 1) w out (by omega) next
    · omega

/-- The program may use the header of an entry. -/
theorem DisposeSite.header_own (site : DisposeSite p lib H cell r a room rows m)
    (lt : i < rows.length) : Owned p.readable p.writable 8 (a + BitVec.ofNat 64 (24 * i), 24) := by
  have fit := site.fit
  have := site.own.aligned
  refine ⟨⟨?_, site.own.read.field (24 * i) 24 (by omega)⟩,
    site.own.write.field (24 * i) 24 (by omega)⟩
  dsimp only at this ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

set_option maxRecDepth 65536 in
/-- The scripts of one transaction. -/
theorem entryCoins (site : DisposeSite p lib H cell r a room rows m) (lt : i < rows.length)
    (now : DisposeState p H cell r a rows.length m (undoOwn (rows.take i)) i u heap) :
    Leads p lib ⟨coreRV64UndoDisposeBase + 50#64, u, heap⟩ fun out =>
      out.pc = coreRV64UndoDisposeBase + 96#64 ∧
        DisposeCoin p H cell r a rows m i lt rows[i].2.length out.regs out.mem := by
  have entry := (site.entries i lt).2
  have some := entry.some
  have own := site.header_own lt
  have ends : ¬rows[i].1 = rows[i].1 + BitVec.ofNat 64 (48 * rows[i].2.length) := by
    have wrap := entry.wrap
    exact fun eq => ends_apart (b := rows[i].1) (n := 48 * rows[i].2.length) (by omega) (by omega)
      eq.symm
  have rest := disposeScripts site lt (rows[i].2.length - 1) 0
  obtain ⟨first, last, -⟩ := site.header_now now (fun g => undoOwn_sub) lt
  have u19 := now.u19
  have code' := site.code.frozen now.same .undoDispose
  unfold DisposeCoin at rest ⊢
  rw [List.take_zero, show rowBlocks [] = [] from rfl, List.append_nil, Nat.mul_zero,
    BitVec.add_zero] at rest
  generalize a + BitVec.ofNat 64 (24 * i) = e at *
  generalize rows[i].1 = b at *
  generalize b + BitVec.ofNat 64 (48 * rows[i].2.length) = z at *
  rv_run code'
  refine leads_branch (fun yes => absurd yes ends) fun _ => ?_
  exact rest _ _ (by omega) ⟨by rv_fact, by rv_fact, now.turn (by clear u19; rv_keeps)⟩

set_option maxRecDepth 65536 in
/-- The block of its coins. -/
theorem entryBlock (site : DisposeSite p lib H cell r a room rows m) (lt : i < rows.length)
    (now : DisposeCoin p H cell r a rows m i lt rows[i].2.length u heap) :
    Leads p lib ⟨coreRV64UndoDisposeBase + 96#64, u, heap⟩ fun out =>
      DisposeState p H cell r a rows.length m (undoOwn (rows.take (i + 1))) (i + 1) out.regs
          out.mem ∧
        (i + 1 < rows.length ∧ out.pc = coreRV64UndoDisposeBase + 50#64 ∨
          i + 1 = rows.length ∧ out.pc = coreRV64UndoDisposeBase + 124#64) := by
  obtain ⟨-, -, now⟩ := now
  have entry := (site.entries i lt).2
  have some := entry.some
  have own := site.header_own lt
  have mem : (rows[i].1, 48 * rows[i].2.length) ∈ undoOwn rows := entry_mem lt (.head _)
  have all : (entryScripts rows[i]).take rows[i].2.length = entryScripts rows[i] :=
    List.take_of_length_le (by simp)
  rw [all] at now
  have heads := (List.pairwise_cons.mp entry.gaps).1
  rw [undoBlocks_eq] at heads
  have live := now.since.still (by omega) entry.nonzero entry.live (fun g inside => by
    rcases List.mem_append.mp inside with inside | inside
    · exact site.gone_apart lt (Nat.le_refl i) g inside _ (.head _)
    · exact (heads g inside).symm) now.sizes
  obtain ⟨-, off⟩ : _ ∧ Apart (rows[i].1, 48 * rows[i].2.length) (disposeStack r) :=
    ⟨trivial, (site.off _ (.tail _ mem)).1⟩
  have size : 48 * rows[i].2.length < 2 ^ 64 := by
    have := entry.wrap
    omega
  have back : ∀ g, g ∈ (undoOwn (rows.take i) ++ rowBlocks (entryScripts rows[i])) ++
      [(rows[i].1, 48 * rows[i].2.length)] ↔ g ∈ undoOwn (rows.take (i + 1)) := fun g => by
    rw [undoOwn_take lt]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    tauto
  obtain ⟨first, -, edge⟩ := site.header_now now (fun g inside => by
    rcases List.mem_append.mp inside with inside | inside
    · exact undoOwn_sub inside
    · exact entry_mem lt (.tail _ (by rwa [undoBlocks_eq]))) lt
  have some' : 0 < 48 * rows[i].2.length := by omega
  obtain ⟨next, last⟩ := row_next (s := 24) (b := a) (k := rows.length) (by decide) (by
    have := site.small
    have := site.fit
    omega) lt
  have u19 := now.u19
  have u20 := now.u20
  have u2 := now.u2
  have nonzero := entry.nonzero
  have code' := site.code.frozen now.same .undoDispose
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := site.host.frozen now.same
  clear entry some all heads mem
  generalize undoOwn (rows.take i) ++ rowBlocks (entryScripts rows[i]) = gone at *
  generalize rows[i].1 = b at *
  generalize 48 * rows[i].2.length = n at *
  generalize place : a + BitVec.ofNat 64 (24 * i) = e at *
  rv_run code'
  refine leads_branch (fun yes => absurd yes nonzero) fun _ => ?_
  rv_run code'
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64UndoDisposeBase + 118#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 80#64 := by subst regs'; rv_fact
  have w10 : w 10 = b := by subst regs'; rv_fact
  have w11 : w 11 = BitVec.ofNat 64 n := by
    subst regs'
    exact (by rv_fact : _ = b + BitVec.ofNat 64 n - b).trans (add_sub_cancel_word _ _)
  replace now := now.turn (w := w) (by
    subst regs'
    clear u19 u20 u2
    rv_keeps)
  clear regs' u2
  have below : w 2 - 4096#64 = r 2 - 4176#64 := by rw [w2, BitVec.sub_sub]; rfl
  have call := leads_delete (r := w) (n := n) site.cover (by rw [w1]; decide)
    (by have := site.stack; rw [below]; region) w11 size (w10 ▸ live)
  refine leads_handed call keep ?_
  rw [w1, w10, below]
  rintro q out top saved - release still
  have q19 : q 19 = e := (saved 19 (by decide)).trans (now.u19.trans place)
  have q20 : q 20 = a + BitVec.ofNat 64 (24 * rows.length) := (saved 20 (by decide)).trans now.u20
  replace now := now.freed site.host.guardFixed site.taken some' release still off (w := q)
    (by rv_keeps)
  clear w1 w2 w10 w11 call below top saved release still u19 u20
  have code' := site.code.frozen now.same .undoDispose
  rv_run code'
  have step := now.next (w := Btcd.RiscV.put q 19 (e + 24#64)) back next (by
    clear q19 q20
    rv_keeps)
  refine leads_branch (fun yes => ?_) fun no => ?_
  · exact .done ⟨step, .inr ⟨last.mp (yes.trans next), rfl⟩⟩
  · refine .done ⟨step, .inl ⟨?_, rfl⟩⟩
    have := mt last.mpr fun eq => no (eq.trans next.symm)
    omega

/-- The other transactions. -/
theorem disposeEntries (site : DisposeSite p lib H cell r a room rows m) :
    ∀ left i u heap, i + left + 1 = rows.length →
      DisposeState p H cell r a rows.length m (undoOwn (rows.take i)) i u heap →
        Leads p lib ⟨coreRV64UndoDisposeBase + 50#64, u, heap⟩ fun out =>
          out.pc = coreRV64UndoDisposeBase + 124#64 ∧
            DisposeState p H cell r a rows.length m (undoOwn rows) rows.length out.regs out.mem := by
  have one (i : Nat) (u : Nat → Word) (heap : Memory) (lt : i < rows.length)
      (now : DisposeState p H cell r a rows.length m (undoOwn (rows.take i)) i u heap) :=
    (entryCoins site lt now).bind fun out both => by
      obtain ⟨pc, w, out⟩ := out
      obtain ⟨rfl, now⟩ := both
      exact entryBlock site lt now
  intro left
  induction left with
  | zero =>
    intro i u heap all now
    refine (one i u heap (by omega) now).mono ?_
    rintro out ⟨next, ⟨more, -⟩ | ⟨last, at_⟩⟩
    · omega
    · rw [last, List.take_length] at next
      exact ⟨at_, next⟩
  | succ left ih =>
    intro i u heap all now
    refine (one i u heap (by omega) now).bind ?_
    rintro ⟨pc, w, out⟩ ⟨next, ⟨-, rfl⟩ | ⟨last, -⟩⟩
    · exact ih (i + 1) w out (by omega) next
    · omega

/-- What the destructor returns: some of the blocks of the undo data, and no empty one. -/
def UndoGone (H : Heap (Data p)) (r : Nat → Word) (a : Word) (room : Nat)
    (rows : List (Word × List (Coin × Word))) (m heap : Memory) : Prop :=
  ∃ gone, (∀ g ∈ gone, g ∈ (a, 24 * room) :: undoOwn rows ∧ 0 < g.2) ∧
    Since H gone [disposeStack r] 0 m heap

set_option maxRecDepth 65536 in
/-- The end of the destructor. -/
theorem disposeEnd (site : DisposeSite p lib H cell r a room rows m) (u20 : u 20 = a)
    (now : DisposeState p H cell r a rows.length m gone i w heap)
    (kept : Keeps [2, 3, 4, 21, 22, 23, 24, 25, 26, 27] u w)
    (sub : ∀ g ∈ gone, g ∈ undoOwn rows) :
    Leads p lib ⟨coreRV64UndoDisposeBase + 128#64, u, heap⟩
      (Handed H ⟨coreRV64UndoDisposeBase, r, m⟩
        (((a, 24 * room) :: undoOwn rows) ++ [disposeStack r])
        fun _ out => UndoGone H r a room rows m out) := by
  obtain ⟨-, edge⟩ := site.vector_now now sub
  have object := site.object
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := site.host.frozen now.same
  have code' := site.code.frozen now.same .undoDispose
  have own := now.since.mine (a := r 2 - 4176#64) (n := 4176) site.taken now.away
  have stack := site.stack
  have link := site.link
  have vector := (List.pairwise_cons.mp site.gaps).1
  have off := (site.off _ (.head _)).1
  have wide : ∀ q ∈ gone ++ [disposeStack r], q ∈ ((a, 24 * room) :: undoOwn rows) ++
      [disposeStack r] := fun q mem => by
    rcases List.mem_append.mp mem with mem | mem
    · exact List.mem_append_left _ (.tail _ (sub q mem))
    · exact List.mem_append_right _ mem
  have live := site.live
  have size := site.small
  have cover := site.cover
  obtain ⟨u2, -, -, -, u21, u22, others, s1, s8, s9, s18, s19, s20, s21, s22, sg, since, away,
    sizes, -⟩ := now
  replace u2 := (kept 2 (by decide)).trans u2
  replace u21 := (kept 21 (by decide)).trans u21
  replace u22 := (kept 22 (by decide)).trans u22
  replace others : Keeps [3, 4, 23, 24, 25, 26, 27] u r := fun k mem =>
    (kept k (by revert k; decide)).trans (others k mem)
  clear kept site
  rv_run code'
  rcases live with ⟨rfl, rfl⟩ | ⟨some, nonzero, live⟩
  · refine leads_branch (fun _ => ?_) fun no => absurd rfl no
    rv_run code'
    rv_run code'
    refine handed_back link (by rv_fact) (by rv_fact) (by rv_keeps) (since.keeps.mono wide)
      ⟨gone, fun g mem => ⟨.tail _ (sub g mem), sizes g mem⟩, since⟩
  · refine leads_branch (fun yes => absurd yes nonzero) fun _ => ?_
    rv_run code'
    rv_run code'
    refine name_regs fun w regs' => ?_
    have w1 : w 1 = r 1 := by subst regs'; rv_fact
    have w2 : w 2 = r 2 := by subst regs'; rv_fact
    have w10 : w 10 = a := by subst regs'; rv_fact
    have w11 : w 11 = BitVec.ofNat 64 (24 * room) := by
      subst regs'
      exact (by rv_fact : _ = a + BitVec.ofNat 64 (24 * room) - a).trans (add_sub_cancel_word _ _)
    have saved : Keeps CoreSha.saved w r := by
      subst regs'
      rv_keeps
    clear regs' s1 s8 s9 s18 s19 s20 s21 s22 sg u2 u20 u21 u22 others edge
    have some' : 0 < 24 * room := by omega
    refine (leads_delete (r := w) (n := 24 * room) cover (w1 ▸ link) (by rw [w2]; region) w11
      size (w10 ▸ since.still some' nonzero live (fun g mem => (vector g (sub g mem)).symm)
        sizes)).mono ?_
    rintro ⟨pc, q, out⟩ ⟨⟨at_, top, kept⟩, -, release⟩
    dsimp only at at_ top kept release
    rw [w10, w2] at release
    have all := since.free release (S := [disposeStack r]) (by simpa using by region)
    refine ⟨⟨at_.trans w1, top.trans w2, fun k mem => (kept k mem).trans (saved k mem)⟩,
      all.keeps.mono fun q mem => ?_, gone ++ [(a, 24 * room)], fun g mem => ?_, all⟩
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      rcases mem with (mem | mem) | mem
      · exact .inl (.inr (sub q mem))
      · exact .inl (.inl mem)
      · exact .inr mem
    · rcases List.mem_append.mp mem with mem | mem
      · exact ⟨.tail _ (sub g mem), sizes g mem⟩
      · obtain rfl := List.mem_singleton.mp mem
        exact ⟨.head _, some'⟩

set_option maxRecDepth 65536 in
/-- The destructor returns only the blocks of the undo data. -/
theorem leads_undoDispose (site : DisposeSite p lib H cell r a room rows m) :
    Leads p lib ⟨coreRV64UndoDisposeBase, r, m⟩
      (Handed H ⟨coreRV64UndoDisposeBase, r, m⟩
        (((a, 24 * room) :: undoOwn rows) ++ [disposeStack r])
        fun _ out => UndoGone H r a room rows m out) := by
  have first := site.first
  have last := site.last
  have object := site.object
  have stack := site.stack
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id site.host
  have gap := site.gap
  have code' := site.code .undoDispose
  rv_run code'
  refine leads_pause (known := fun mid => Changes [disposeStack r] m mid ∧
    ((readLE mid (r 2 - 8#64) 8 = r 1 ∧ readLE mid (r 2 - 16#64) 8 = r 8 ∧
      readLE mid (r 2 - 24#64) 8 = r 9 ∧ readLE mid (r 2 - 32#64) 8 = r 18) ∧
      readLE mid (r 2 - 40#64) 8 = r 19 ∧ readLE mid (r 2 - 48#64) 8 = r 20 ∧
        readLE mid (r 2 - 56#64) 8 = r 21 ∧ readLE mid (r 2 - 64#64) 8 = r 22 ∧
          readLE mid (r 2 - 72#64) 8 = readLE mid cell 8)) ⟨by region, by
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact⟩ ?_
  rintro mid ⟨stores, ⟨s1, s8, s9, s18⟩, s19, s20, s21, s22, sg⟩
  have still : Frozen p m mid := changes_frozen stores (by simpa using by region)
  have since : Since H [] [disposeStack r] 0 m mid :=
    .changes stores (by simpa using site.taken)
  have start (w : Nat → Word) (w2 : w 2 = r 2 - 80#64)
      (w18 : 0 < rows.length → w 18 = 28#64) (w19 : w 19 = a)
      (w20 : w 20 = a + BitVec.ofNat 64 (24 * rows.length)) (w21 : w 21 = r 10)
      (w22 : w 22 = cell) (kept : Keeps [3, 4, 23, 24, 25, 26, 27] w r) :
      DisposeState p H cell r a rows.length m (undoOwn (rows.take 0)) 0 w mid :=
    ⟨w2, w18, by rw [w19, Nat.mul_zero, BitVec.add_zero], w20, w21, w22, kept, s1, s8, s9, s18, s19,
      s20, s21, s22, sg, since, by simp [undoOwn], by simp [undoOwn], still⟩
  have code' := site.code.frozen still .undoDispose
  clear s1 s8 s9 s18 s19 s20 s21 s22 sg slot guard slotValue
  refine leads_branch (fun yes => ?_) fun no => ?_
  · have none : rows.length = 0 := by
      rcases Nat.eq_zero_or_pos rows.length with none | some
      · exact none
      · have := site.small
        have := site.fit
        exact absurd yes.symm (ends_apart (by omega) (by omega))
    refine name_regs fun w regs' => ?_
    have w20 : w 20 = a := by
      subst regs'
      exact (by rv_fact : _ = a + BitVec.ofNat 64 (24 * rows.length)).trans yes.symm
    replace start := start w (by subst regs'; rv_fact) (fun some => by omega)
      (by subst regs'; rv_fact) (by rw [w20, none, Nat.mul_zero, BitVec.add_zero])
      (by subst regs'; rv_fact) (by subst regs'; rv_fact) (by subst regs'; rv_keeps)
    exact disposeEnd site w20 start (fun _ _ => rfl) (fun g => undoOwn_sub)
  · have some : 0 < rows.length := Nat.pos_of_ne_zero fun none => no (by
      rw [none, Nat.mul_zero, BitVec.add_zero])
    rv_run code' 50
    refine name_regs fun w regs' => ?_
    replace start := start w (by subst regs'; rv_fact) (fun some => by subst regs'; rv_fact)
      (by subst regs'; rv_fact) (by subst regs'; rv_fact)
      (by subst regs'; rv_fact) (by subst regs'; rv_fact) (by subst regs'; rv_keeps)
    refine (disposeEntries site (rows.length - 1) 0 w mid (by omega) start).bind ?_
    rintro ⟨pc, q, out⟩ ⟨rfl, now⟩
    dsimp only at now ⊢
    obtain ⟨first, -⟩ := site.vector_now now fun g => id
    have q21 := now.u21
    have code' := site.code.frozen now.same .undoDispose
    rv_run code' 128
    exact disposeEnd site (by rv_fact) now (by clear q21; rv_keeps) fun g => id

end BtcLean.Impl.ISA.RV64.Chain
