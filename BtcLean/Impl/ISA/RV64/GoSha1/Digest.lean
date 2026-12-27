import BtcLean.Impl.ISA.RV64.GoSha1.DigestPad

/-!
  # The bytes of a hash from btcd's SHA-1 digest on RV64

  Checked claims:
  * `leads_digest`: checkSum returns the hash of the message.
-/

namespace BtcLean.Impl.ISA.RV64.GoSha1

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Core.Sha (slice)
open Wide

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u : Nat → Word} {n k : Nat}
  {msg : List UInt8}

set_option maxRecDepth 65536

/-- The ranges that checkSum may change. -/
abbrev sums (r : Nat → Word) : List (Word × Nat) :=
  [(r 10, 104), (r 2 - 296#64, 296), (r 2 + 8#64, 32)]

/-- The array for the bytes of the hash is cleared. -/
theorem leads_empty (call : DigestCall p m r msg) (stage : DigestFrame p m r (sums r) u heap)
    (held : GoShortDigest.Stream .sha1 heap (r 10)
      (msg ++ Core.ShortHash.sha1.padding msg.length)) :
    Leads p lib ⟨1362998#64, u, heap⟩ fun t =>
      t.pc = 1363092#64 ∧ t.regs 5 = r 10 ∧ t.regs 6 = r 2 - 20#64 ∧
        DigestFrame p m r (sums r) t.regs t.mem ∧
          GoShortDigest.Stream .sha1 t.mem (r 10)
            (msg ++ Core.ShortHash.sha1.padding msg.length) := by
  obtain ⟨link, stack, args, guard, room, digest, stream, total, apart⟩ := call
  obtain ⟨prog, u2, u27, ra, ptr, changes⟩ := stage
  have code := prog.methods .sha1CheckSum
  have used : readLE heap (r 10 + 88#64) 8 = 0#64 := by
    refine held.used.trans ?_
    rw [List.length_append, Core.ShortHash.padding_length]
  rv_run code
  rv_run code 428
  refine .done ⟨rfl, ?_, ?_, ⟨‹_›, ?_, ?_, ?_, ?_, ?_⟩,
    ?_⟩
  all_goals dsimp only
  · rv_fact
  · rv_fact
  · rv_fact
  · rv_fact
  · rv_fact
  · rv_fact
  · rv_fact
  · exact held.changes (qs := [(r 2 - 20#64, 20)]) (by region) (by region)

/-- Store one word of the hash and forget how. -/
local macro "rv_word " code:ident cut:num i:num bytes:ident changed:ident : tactic => `(tactic|
  (rv_run $code $cut
   generalize same : Btcd.RiscV.storeLE 1 (Btcd.RiscV.storeLE 1 (Btcd.RiscV.storeLE 1
     (Btcd.RiscV.storeLE 1 _ _ _) _ _) _ _) _ _ = next at *
   replace $bytes := GoShortDigest.words_next (h := .sha1) (i := $i) (heap := next) (by decide)
     $bytes (by rw [← same]; simp only [Tokenizer.word, Nat.reduceMul]; region)
     (by
       rw [← same]
       simp only [Tokenizer.word, Nat.reduceMul]
       refine GoDigest.slice_word ?_ ?_ ?_ ?_ <;> simp only [readMemory, BitVec.add_zero])
   replace $changed := Changes.trans $changed (by rw [← same]; region : Changes _ _ next)
   clear same))

/-- The words of the state become the bytes of the hash. -/
theorem leads_words (call : DigestCall p m r msg) (stage : DigestFrame p m r (sums r) u heap)
    (held : GoShortDigest.Stream .sha1 heap (r 10)
      (msg ++ Core.ShortHash.sha1.padding msg.length))
    (u5 : u 5 = r 10) (u6 : u 6 = r 2 - 20#64) : Leads p lib ⟨1363092#64, u, heap⟩ fun t =>
      t.pc = 1363252#64 ∧ t.regs 6 = r 2 - 20#64 ∧ DigestFrame p m r (sums r) t.regs t.mem ∧
        slice t.mem (r 2 - 20#64) 20 = Sha1.sha1 msg := by
  obtain ⟨link, stack, args, guard, room, digest, stream, total, apart⟩ := call
  obtain ⟨prog, u2, u27, ra, ptr, changes⟩ := stage
  have code := prog.methods .sha1CheckSum
  have hash := held.held.digest
  have bytes : slice heap (r 2 - 20#64) (4 * 0) =
    (Core.ShortHash.sha1.unpack (Core.ShortHash.chaining heap (r 10))).take (4 * 0) := rfl
  have changed : Changes [(r 2 - 20#64, 20)] heap heap := .refl
  rv_word code 460 0 bytes changed
  rv_word code 492 1 bytes changed
  rv_word code 524 2 bytes changed
  rv_word code 556 3 bytes changed
  rv_word code 588 4 bytes changed
  refine .done ⟨rfl, ?_, ⟨‹_›, ?_, ?_, ?_, ?_, ?_⟩,
    (bytes.trans (List.take_of_length_le (Nat.le_refl 20))).trans hash⟩
  all_goals dsimp only
  all_goals rv_fact

/-- The hash goes to the frame of the caller. -/
theorem leads_result (call : DigestCall p m r msg)
    (stage : DigestFrame p m r (sums r) u heap) (u6 : u 6 = r 2 - 20#64)
    (bytes : slice heap (r 2 - 20#64) 20 = Sha1.sha1 msg) :
    Leads p lib ⟨1363252#64, u, heap⟩ (GoReturned ⟨1362664#64, r, m⟩ (sums r) fun _ out =>
      slice out (r 2 + 8#64) 20 = Sha1.sha1 msg) := by
  obtain ⟨link, stack, args, guard, room, digest, stream, total, apart⟩ := call
  obtain ⟨prog, u2, u27, ra, ptr, changes⟩ := stage
  have code := prog.methods .sha1CheckSum
  rv_run code
  rv_go_return
  rw [← bytes]
  rw [show r 2 - 20#64 = r 2 + 18446744073709551596#64 from BitVec.sub_eq_add_neg _ _]
  refine GoShortDigest.slice_bytes fun i lt => ?_
  interval_cases i <;> simp only [readMemory, BitVec.add_zero, addLiterals, BitVec.add_assoc] <;>
    first | simp only [loaded_again] | simp only [loaded_first]

/-- checkSum returns the hash of the message. The digest is not the one of the
message any more. -/
theorem leads_digest (prog : Program p m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : DigestCall p m r msg) : Leads p lib ⟨1362664#64, r, m⟩
      (GoReturned ⟨1362664#64, r, m⟩ (sums r) fun _ out =>
        slice out (r 2 + 8#64) 20 = Sha1.sha1 msg) := by
  refine (leads_enter prog call).bind fun ⟨_, u, h⟩ ⟨at_, u10, one⟩ => ?_
  cases at_
  refine (leads_zeros keep call u10 one).bind fun ⟨_, u, h⟩ ⟨at_, u10, u5, zero, two⟩ => ?_
  cases at_
  refine (leads_pad keep call two u10 u5 zero).bind fun ⟨_, u, h⟩ ⟨at_, three, held⟩ => ?_
  cases at_
  refine (leads_empty call three held).bind fun ⟨_, u, h⟩ ⟨at_, u5, u6, four, held⟩ => ?_
  cases at_
  refine (leads_words call four held u5 u6).bind fun ⟨_, u, h⟩ ⟨at_, u6, five, bytes⟩ => ?_
  cases at_
  exact leads_result call five u6 bytes

end BtcLean.Impl.ISA.RV64.GoSha1
