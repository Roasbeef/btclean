import BtcLean.Impl.ISA.RV64.GoSha256.DigestPad

/-!
  # The bytes of a hash from btcd's SHA-256 digest on RV64

  Checked claims:
  * `leads_digest`: checkSum returns the hash of the message
-/

namespace BtcLean.Impl.ISA.RV64.GoSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Core.Sha (slice)
open Wide

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u : Nat → Word} {n k : Nat}
  {msg : List UInt8}

set_option maxRecDepth 65536

/-- The state after the bytes of the hash are in the frame. -/
structure OutputStage (p : Permissions) (m : Memory) (r : Nat → Word) (msg : List UInt8)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The program is in memory. -/
  prog : Program p heap
  /-- The stack pointer. -/
  top : u 2 = r 2 - 144#64
  /-- The goroutine. -/
  routine : u 27 = r 27
  /-- The source of the copy. -/
  source : u 8 = r 2 - 32#64
  /-- The destination of the copy. -/
  target : u 7 = r 2 + 8#64
  /-- The end of the source. -/
  stop : u 6 = r 2
  /-- The saved return address. -/
  link : readLE heap (r 2 - 144#64) 8 = r 1
  /-- The memory that differs. -/
  changes : Changes [(r 10, 120), (r 2 - 304#64, 304), (r 2 + 8#64, 40)] m heap
  /-- The digest covers the padded message. -/
  stream : ShaStream.At heap (r 10) (msg ++ Sha256.padding msg.length)
  /-- The bytes of the hash. -/
  bytes : slice heap (r 2 - 32#64) 32 = Sha256.sha256 msg

/-- The array for the bytes of the hash is cleared. -/
theorem leads_empty (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : DigestCall p m r msg) (stage : DigestStage p m r msg u heap) :
    Leads p lib ⟨4141124#64, u, heap⟩ fun t =>
      t.pc = 4141180#64 ∧ t.regs 5 = r 10 ∧ DigestStage p m r msg t.regs t.mem := by
  obtain ⟨link, stack, args, guard, room, digest, stream, total, apart⟩ := call
  obtain ⟨prog, u2, u27, ra, ptr, changes, held⟩ := stage
  have code := prog.methods .sha256CheckSum
  have used : readLE heap (r 10 + 96#64) 8 = 0#64 := by
    refine held.used.trans ?_
    rw [Sha256.pending_length, GoDigest.padded_length]
  rv_run code
  rv_run code 286
  refine (leads_clear (n := 4) (d := 6) (a := r 2 + 18446744073709551584#64)
    (exit := 4141180#64) rfl (by decide) (by decide) keep ?_).bind ?_
  · intro i lt heap same
    have code := code.frozen same
    rv_round code lt
  intro ⟨pc, q, h⟩ ⟨at_, regs, zeroed, zero, same⟩
  simp only [Nat.reduceMul] at at_ regs zeroed same
  subst at_ regs
  clear zero
  refine .done ⟨rfl, ?_, prog.frozen same, ?_, ?_, ?_, ?_, ?_,
    GoDigest.stream_changes held zeroed (by region)⟩
  all_goals dsimp only
  all_goals rv_fact

/-- Store one word of the hash and forget how. -/
local macro "rv_word " code:ident cut:num i:num bytes:ident changed:ident : tactic => `(tactic|
  (rv_run $code $cut
   generalize same : Btcd.RiscV.storeLE 1 (Btcd.RiscV.storeLE 1 (Btcd.RiscV.storeLE 1
     (Btcd.RiscV.storeLE 1 _ _ _) _ _) _ _) _ _ = next at *
   replace $bytes := GoDigest.words_next (i := $i) (heap := next) (by decide) $bytes
     (by rw [← same]; simp only [Tokenizer.word, Nat.reduceMul]; region)
     (by
       rw [← same]
       simp only [Tokenizer.word, Nat.reduceMul]
       refine GoDigest.slice_word ?_ ?_ ?_ ?_ <;> simp only [readMemory, BitVec.add_zero])
   replace $changed := Changes.trans $changed (by rw [← same]; region : Changes _ _ next)
   clear same))

/-- The words of the state become the bytes of the hash. -/
theorem leads_words (call : DigestCall p m r msg) (stage : DigestStage p m r msg u heap)
    (u5 : u 5 = r 10) : Leads p lib ⟨4141180#64, u, heap⟩ fun t =>
      t.pc = 4141470#64 ∧ OutputStage p m r msg t.regs t.mem := by
  obtain ⟨link, stack, args, guard, room, digest, stream, total, apart⟩ := call
  obtain ⟨prog, u2, u27, ra, ptr, changes, held⟩ := stage
  have code := prog.methods .sha256CheckSum
  have variant : readLE heap (r 10 + 112#64) 1 = 0#64 := GoDigest.byte_zero.mpr held.variant
  have hash : _ = Sha256.sha256 msg :=
    (congrArg _ (GoDigest.Held.of held).words).trans (GoDigest.hash_running msg).symm
  have bytes : slice heap (r 2 - 32#64) (4 * 0) =
    (Sha256.stateBytes (Core.Sha.chaining heap (r 10))).take (4 * 0) := rfl
  have changed : Changes [(r 2 - 32#64, 32)] heap heap := .refl
  rv_word code 358 0 bytes changed
  rv_word code 392 1 bytes changed
  rv_word code 426 2 bytes changed
  rv_word code 460 3 bytes changed
  rv_word code 494 4 bytes changed
  rv_word code 528 5 bytes changed
  rv_word code 562 6 bytes changed
  rv_run code
  rv_word code 614 7 bytes changed
  refine .done ⟨rfl, ‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    GoDigest.stream_changes held changed (by region),
    (bytes.trans (List.take_of_length_le (Nat.le_refl 32))).trans hash⟩
  all_goals dsimp only
  all_goals rv_fact

set_option maxHeartbeats 1000000 in
-- Each round of the loop copies eight bytes one by one.
/-- The hash goes to the frame of the caller. -/
theorem leads_result (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : DigestCall p m r msg) (stage : OutputStage p m r msg u heap) :
    Leads p lib ⟨4141470#64, u, heap⟩ (GoReturned ⟨4140856#64, r, m⟩
      [(r 10, 120), (r 2 - 304#64, 304), (r 2 + 8#64, 40)] fun _ out =>
        slice out (r 2 + 8#64) 32 = Sha256.sha256 msg ∧
          ShaStream.At out (r 10) (msg ++ Sha256.padding msg.length)) := by
  obtain ⟨link, stack, args, guard, room, digest, stream, total, apart⟩ := call
  obtain ⟨prog, u2, u27, u8, u7, u6, ra, changes, held, bytes⟩ := stage
  have code := prog.methods .sha256CheckSum
  refine (leads_duplicate (n := 4) (w := 5) u7
    (u8.trans (show _ = r 2 + 18446744073709551584#64 from BitVec.sub_eq_add_neg _ _))
    (exit := 4141542#64) (by decide) (by decide) ?_ keep ?_).bind ?_
  · region
  · intro i lt x heap same
    have code := code.frozen same
    rv_round code lt
  intro ⟨pc, q, h⟩ ⟨at_, regs, copied, same, frozen⟩
  simp only [Nat.reduceMul] at at_ regs copied same
  obtain ⟨x, regs⟩ := regs
  subst at_ regs
  have code := code.frozen frozen
  rv_run code
  rv_go_return
  refine ⟨?_, GoDigest.stream_changes held copied (by region)⟩
  rw [← bytes, show r 2 - 32#64 = r 2 + 18446744073709551584#64 from BitVec.sub_eq_add_neg _ _]
  exact Core.Sha.slice_congr fun i lt => same i lt

/-- checkSum returns the hash of the message. The digest is not the one of the
message any more. -/
theorem leads_digest (prog : Program p m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : DigestCall p m r msg) : Leads p lib ⟨4140856#64, r, m⟩ (GoReturned ⟨4140856#64, r, m⟩
      [(r 10, 120), (r 2 - 304#64, 304), (r 2 + 8#64, 40)] fun _ out =>
        slice out (r 2 + 8#64) 32 = Sha256.sha256 msg ∧
          ShaStream.At out (r 10) (msg ++ Sha256.padding msg.length)) := by
  refine (leads_zeros prog keep call).bind fun ⟨_, u, h⟩ ⟨at_, one⟩ => ?_
  cases at_
  refine (leads_pad keep call one).bind fun ⟨_, u, h⟩ ⟨at_, two⟩ => ?_
  cases at_
  refine (leads_empty keep call two).bind fun ⟨_, u, h⟩ ⟨at_, u5, three⟩ => ?_
  cases at_
  refine (leads_words call three u5).bind fun ⟨_, u, h⟩ ⟨at_, four⟩ => ?_
  cases at_
  exact leads_result keep call four

end BtcLean.Impl.ISA.RV64.GoSha256
