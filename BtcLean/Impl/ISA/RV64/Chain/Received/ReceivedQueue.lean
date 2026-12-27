import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.TableAt
import BtcLean.Impl.ISA.RV64.Chain.MostWork.Selecting
import BtcLean.Impl.ISA.RV64.Chain.Received.DequeAt
import BtcLean.Impl.ISA.RV64.Chain.Tips.ChainCode

/-!
  # The queue of blocks in `ReceivedBlockTransactions` of Core on RV64

  Checked claims:
  * `leads_receivedQueue`: the function makes a queue that holds the new block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell chainman e : Word}
  {u : Nat → Word} {m : Memory} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- `ReceivedBlockTransactions` makes a `std::deque` at `sp + 184` that holds the block in S1,
with a table of eight entries and one chunk. -/
theorem leads_receivedQueue (cover : TipCover p lib H) (host : Host p lib cell m)
    (code : ChainCode p m) (stack : Owned p.readable p.writable 16 (u 2 - 4160#64, 4560))
    (taken : H.Owned m (u 2 - 4160#64) 4560) (room : ∃ k, H.room m (k + 2))
    (u9 : u 9 = e) (u21 : u 21 = chainman) (u25 : u 25 = cell)
    (next : ∀ (v : Nat → Word) (fin : Memory) (table chunk : Word),
      DequeAt p H (u 2 + 184#64) ⟨table, 8, 3, [chunk], 0⟩ [e] fin → Unused H m (table, 64) →
      Unused H m (chunk, 512) → readLE fin (u 2 + 48#64) 8 = e →
      Since H [] [(u 2 - 4160#64, 4424)] 2 m fin → Frozen p m fin →
      Copy m fin (u 2 + 264#64) (u 2 + 264#64) 136 → v 2 = u 2 → v 9 = e → v 10 = chunk →
      v 15 = chunk + 504#64 → v 19 = chainman + 4096#64 → v 20 = chainman + 2600#64 →
      v 21 = chainman → v 22 = chainman + 2592#64 → v 23 = u 2 + 184#64 →
      v 24 = u 2 + 160#64 → v 25 = cell → Keeps [3, 4, 26, 27] v u →
      Leads p lib ⟨coreRV64ReceivedBlockBase + 456#64, v, fin⟩ post) :
    Leads p lib ⟨coreRV64ReceivedBlockBase + 350#64, u, m⟩ post := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code.chain .receivedBlock
  rv_run code'
  refine leads_pause (known := fun m1 => Changes [(u 2 + 192#64, 72)] m m1 ∧
    readLE m1 (u 2 + 192#64) 8 = 8#64 ∧ Host p lib cell m1 ∧ ChainCode p m1)
    ⟨by region, by rv_fact, by assumption, by assumption⟩ ?_
  intro m1 ⟨stores, size, host, code⟩
  have low : Part (u 2 - 4096#64, 4096) (u 2 - 4160#64, 4560) := by region
  have object' : Part (u 2 + 192#64, 72) (u 2 - 4160#64, 4560) := by region
  have step1 : Since H [] [(u 2 + 192#64, 72)] 0 m m1 :=
    .changes stores (List.forall_mem_singleton.mpr (used_part taken object'))
  have taken1 := step1.owned taken
  have start : Later p m1 m1 := .refl
  have left : ∃ k, H.room m1 (k + 1) := by
    obtain ⟨k, all⟩ := room
    exact ⟨k + 1, step1.room (k + 2) all⟩
  rv_heap (leads_new (n := 64) cover.heaps (room := by
    rw [units_one (by decide)]
    exact left)) with q out same2 kept2 grant
  obtain ⟨table, q10⟩ : ∃ a, q 10 = a := ⟨_, rfl⟩
  rw [q10] at grant
  have code' := code.chain .receivedBlock
  have first := unused_grant grant
  have tableOwn := granted_own grant
  rv_run code'
  have grantStep : Since H [] [(u 2 - 4096#64, 4096)] 1 m1 out := .grant grant
  refine leads_pause (known := fun m2 => Changes [(u 2 + 184#64, 8)] out m2 ∧
    readLE m2 (u 2 + 184#64) 8 = table ∧ Host p lib cell m2 ∧ ChainCode p m2)
    ⟨by region, by rv_fact, by assumption, by assumption⟩ ?_
  intro m2 ⟨stores2, tableValue, host, code⟩
  have slot184 : Part (u 2 + 184#64, 8) (u 2 - 4160#64, 4560) := by region
  have step2 : Since H [] [(u 2 + 184#64, 8)] 0 out m2 := .changes stores2
    (List.forall_mem_singleton.mpr (used_part (grantStep.owned taken1) slot184))
  have left' : ∃ k, H.room m2 (k + 1) := by
    obtain ⟨k, all⟩ := room
    exact ⟨k, step2.room (k + 1) (grantStep.room (k + 1) (step1.room (k + 2) all))⟩
  rv_heap (leads_new (n := 512) cover.heaps (room := by
    rw [units_one (by decide)]
    exact left')) with q2 out2 same3 kept3 grant2
  obtain ⟨chunk, q10'⟩ : ∃ a, q2 10 = a := ⟨_, rfl⟩
  rw [q10'] at grant2
  have code' := code.chain .receivedBlock
  have second := unused_grant grant2
  have chunkOwn := granted_own grant2
  rv_run code' 456
  have frame : H.Owned m2 (u 2 + 184#64) 80 := used_part
    (step2.owned (grantStep.owned taken1))
    (by region : Part (u 2 + 184#64, 80) (u 2 - 4160#64, 4560))
  have tableUsed : H.Owned m2 table 64 := step2.owned (H.inside _ _ _ grant.live)
  have chunkUsed : H.Owned out2 chunk 512 := H.inside _ _ _ grant2.live
  have apartChunk : Apart (chunk, 512) (table, 64) := second.apart tableUsed
  have chunkOff : Apart (chunk, 512) (u 2 + 184#64, 80) := second.apart frame
  have frame1 : H.Owned m1 (u 2 + 184#64) 80 := used_part taken1
    (by region : Part (u 2 + 184#64, 80) (u 2 - 4160#64, 4560))
  have tableOff : Apart (table, 64) (u 2 + 184#64, 80) := first.apart frame1
  have entryPart : Part (table + 24#64, 8) (table, 64) := by region
  have slotPart : Part (chunk, 8) (chunk, 512) := .head (by decide)
  have low48 : Apart (table, 64) (u 2 + 48#64, 8) := first.apart (used_part taken1
    (by region : Part (u 2 + 48#64, 8) (u 2 - 4160#64, 4560)))
  have chunk48 : Apart (chunk, 512) (u 2 + 48#64, 8) := second.apart (used_part
    (step2.owned (grantStep.owned taken1))
    (by region : Part (u 2 + 48#64, 8) (u 2 - 4160#64, 4560)))
  have tableRight := tableOwn.write
  have chunkRight := chunkOwn.write
  refine leads_pause (known := fun m3 => Changes [(u 2 + 200#64, 64), (u 2 + 48#64, 8),
      (chunk, 8), (table + 24#64, 8)] out2 m3 ∧
    readLE m3 (u 2 + 200#64) 8 = chunk ∧ readLE m3 (u 2 + 208#64) 8 = chunk ∧
    readLE m3 (u 2 + 216#64) 8 = chunk + 512#64 ∧ readLE m3 (u 2 + 224#64) 8 = table + 24#64 ∧
    readLE m3 (u 2 + 232#64) 8 = chunk + 8#64 ∧ readLE m3 (u 2 + 240#64) 8 = chunk ∧
    readLE m3 (u 2 + 248#64) 8 = chunk + 512#64 ∧ readLE m3 (u 2 + 256#64) 8 = table + 24#64 ∧
    readLE m3 (table + 24#64) 8 = chunk ∧ readLE m3 chunk 8 = e ∧
    readLE m3 (u 2 + 48#64) 8 = e) ⟨by region, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩ ?_
  intro m3 ⟨stores3, at16, at24, at32, at40, at48, at56, at64, at72, entry, item, saved⟩
  have object : Part (u 2 + 184#64, 80) (u 2 - 4160#64, 4560) := by region
  have callee : Apart (u 2 - 4096#64, 4096) (u 2 + 184#64, 16) := by region
  have head16 : Copy out2 m3 (u 2 + 184#64) (u 2 + 184#64) 16 := changes_copy stores3 (by
    refine List.forall_mem_cons.mpr ⟨by region, List.forall_mem_cons.mpr ⟨by region,
      List.forall_mem_cons.mpr ⟨?_, List.forall_mem_singleton.mpr ?_⟩⟩⟩
    · exact (chunkOff.mono slotPart).mono_right (.head (by decide))
    · exact (tableOff.mono entryPart).mono_right (.head (by decide)))
  have keep2 : Copy m2 out2 (u 2 + 184#64) (u 2 + 184#64) 16 :=
    (Since.grant grant2).copy (used_part frame (.head (by decide)))
      (List.forall_mem_singleton.mpr callee)
  have keep1 : Copy m1 m2 (u 2 + 192#64) (u 2 + 192#64) 8 :=
    copy_keep ((Since.grant grant).copy (used_part taken1
      (by region : Part (u 2 + 192#64, 8) (u 2 - 4160#64, 4560)))
      (List.forall_mem_singleton.mpr (by region))) stores2
      (List.forall_mem_singleton.mpr (by region))
  have tableField : readLE m3 (u 2 + 184#64) 8 = table := by
    have := copy_trans head16 keep2
    exact (read_copied (copy_head this (by decide))).trans tableValue
  have sizeField : readLE m3 (u 2 + 192#64) 8 = 8#64 := by
    have later := copy_slice (o := 8) (k := 8) (copy_trans head16 keep2) (by decide)
    rw [BitVec.add_assoc] at later
    exact (read_copied later).trans ((read_copied keep1).trans size)
  have larger : Since H [] [(u 2 - 4160#64, 4424)] 0 m m1 :=
    step1.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)
  have small : Part (u 2 - 4096#64, 4096) (u 2 - 4160#64, 4424) := by region
  have tableNew : Unused H m (table, 64) := first.since step1
  have chunkNew : Unused H m (chunk, 512) :=
    ((second.since step2).since grantStep).since step1
  have held : H.Owned out2 (u 2 + 184#64) 80 := (Since.grant grant2).owned frame
  have final : Since H [] [(u 2 + 200#64, 64), (u 2 + 48#64, 8), (chunk, 8),
      (table + 24#64, 8)] 0 out2 m3 := .changes stores3 (List.forall_mem_cons.mpr
    ⟨used_part held (by region : Part (u 2 + 200#64, 64) (u 2 + 184#64, 80)),
      List.forall_mem_cons.mpr
        ⟨used_part ((Since.grant grant2).owned (step2.owned (grantStep.owned taken1)))
          (by region : Part (u 2 + 48#64, 8) (u 2 - 4160#64, 4560)),
        List.forall_mem_cons.mpr ⟨used_part chunkUsed slotPart, List.forall_mem_singleton.mpr
          (used_part ((Since.grant grant2).owned tableUsed) entryPart)⟩⟩⟩)
  have inOut : Since H [] [(u 2 - 4160#64, 4424)] (0 + units 64 + 0 + units 512 + 0) m m3 :=
    (((larger.trans (.grant grant) (by simp) (List.forall_mem_singleton.mpr
      (.inl ⟨_, .head _, small⟩))).trans step2 (by simp) (List.forall_mem_singleton.mpr
      (.inl ⟨_, .head _, by region⟩))).trans (.grant grant2) (by simp)
      (List.forall_mem_singleton.mpr (.inl ⟨_, .head _, small⟩))).trans final (by simp)
      (List.forall_mem_cons.mpr ⟨.inl ⟨_, .head _, by region⟩, List.forall_mem_cons.mpr
        ⟨.inl ⟨_, .head _, by region⟩, List.forall_mem_cons.mpr
          ⟨.inr fun x hit => chunkNew x (slotPart x hit),
            List.forall_mem_singleton.mpr (.inr fun x hit => tableNew x (entryPart x hit))⟩⟩⟩)
  rw [units_one (by decide), units_one (by decide)] at inOut
  have tableHeld : H.Owned m3 table 64 := final.owned ((Since.grant grant2).owned tableUsed)
  have chunkHeld : H.Owned m3 chunk 512 := final.owned chunkUsed
  have queue : DequeAt p H (u 2 + 184#64) ⟨table, 8, 3, [chunk], 0⟩ [e] m3 := by
    have field (o : Nat) (v : Word) (at_ : readLE m3 (u 2 + (184#64 + BitVec.ofNat 64 o)) 8 = v) :
        readLE m3 (u 2 + 184#64 + BitVec.ofNat 64 o) 8 = v := by
      rwa [BitVec.add_assoc]
    refine ⟨?_, by simp, ?_, ?_, ?_, ?_, ?_, ⟨grant.nonzero, ?_⟩, ?_, tableField,
      field 8 _ sizeField, ?_, field 24 _ at24, field 32 _ at32, field 40 _ at40,
      ?_, field 56 _ at56, field 64 _ at64, field 72 _ at72, ?_, ?_⟩
    · change 0 < 64
      decide
    · change 3 + 1 ≤ 8
      decide
    · change 8 < 2 ^ 32
      decide
    · refine List.forall_mem_cons.mpr ⟨by region, List.forall_mem_cons.mpr
        ⟨?_, List.forall_mem_singleton.mpr ?_⟩⟩
      · change Owned p.readable p.writable 8 (table, 64)
        region
      · change Owned p.readable p.writable 8 (chunk, 512)
        region
    · exact List.forall_mem_cons.mpr ⟨final.owned held, List.forall_mem_cons.mpr
        ⟨tableHeld, List.forall_mem_singleton.mpr chunkHeld⟩⟩
    · exact List.pairwise_cons.mpr ⟨List.forall_mem_cons.mpr
        ⟨tableOff.symm, List.forall_mem_singleton.mpr chunkOff.symm⟩, List.pairwise_cons.mpr
          ⟨List.forall_mem_singleton.mpr apartChunk.symm, List.pairwise_singleton _ _⟩⟩
    · exact final.blocks table 64 (by decide) grant.nonzero ((Since.grant grant2).blocks table 64
        (by decide) grant.nonzero (step2.blocks table 64 (by decide) grant.nonzero grant.live
        (by simp)) (by simp)) (by simp)
    · exact List.forall_mem_singleton.mpr ⟨grant2.nonzero,
        final.blocks chunk 512 (by decide) grant2.nonzero grant2.live (by simp)⟩
    · exact field 16 _ (at16.trans (by simp [DequeShape.slot, DequeShape.chunk]))
    · exact field 48 _ (at48.trans (by simp [DequeShape.slot, DequeShape.chunk]))
    · intro n c at_
      rcases n with _ | n
      · obtain rfl : chunk = c := by simpa using at_
        exact entry
      · simp at at_
    · intro k x at_
      rcases k with _ | k
      · obtain rfl : e = x := by simpa using at_
        refine (congrArg (readLE m3 · 8) ?_).trans item
        simp [DequeShape.slot, DequeShape.chunk]
      · simp at at_
  have own : Changes [(u 2 - 4160#64, 4560)] m m1 := changes_parts stores
    (List.forall_mem_singleton.mpr ⟨_, List.mem_singleton_self _, object'⟩)
  have frozen : Frozen p m m3 := by
    refine ((((changes_frozen own (List.forall_mem_singleton.mpr stack.write)).trans same2).trans
      (changes_frozen (changes_parts (qs := [(u 2 - 4160#64, 4560)]) stores2
        (List.forall_mem_singleton.mpr ⟨_, List.mem_singleton_self _, slot184⟩))
        (List.forall_mem_singleton.mpr stack.write))).trans same3).trans
      (changes_frozen (changes_parts (qs := [(u 2 - 4160#64, 4560), (chunk, 512), (table, 64)])
        stores3 (List.forall_mem_cons.mpr ⟨⟨_, .head _, by region⟩, List.forall_mem_cons.mpr
          ⟨⟨_, .head _, by region⟩, List.forall_mem_cons.mpr
            ⟨⟨_, .tail _ (.head _), slotPart⟩, List.forall_mem_singleton.mpr
              ⟨_, .tail _ (.tail _ (.head _)), entryPart⟩⟩⟩⟩))
        (List.forall_mem_cons.mpr ⟨stack.write, List.forall_mem_cons.mpr
          ⟨chunkRight, List.forall_mem_singleton.mpr tableRight⟩⟩))
  have canary : Copy m m3 (u 2 + 264#64) (u 2 + 264#64) 136 := inOut.copy
    (used_part taken (by region : Part (u 2 + 264#64, 136) (u 2 - 4160#64, 4560)))
    (List.forall_mem_singleton.mpr (by region))
  refine next _ m3 table chunk queue tableNew chunkNew saved inOut frozen canary
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rv_fact
  · rv_fact
  · rv_fact
  · rv_fact
  · exact BitVec.add_comm _ _
  · change 2592#64 + (chainman + 8#64) = chainman + 2600#64
    rw [BitVec.add_comm, BitVec.add_assoc]
    rfl
  · rv_fact
  · exact BitVec.add_comm _ _
  · rv_fact
  · rv_fact
  · rv_fact
  · rv_keeps

end BtcLean.Impl.ISA.RV64.Chain
