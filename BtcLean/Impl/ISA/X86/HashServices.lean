import BtcLean.Impl.ISA.X86.HashJoinedCalls
import BtcLean.Impl.ISA.X86.HashRuntime

/-!
  # The split library serves btcd's script loop on x86-64

  Checked claims:
  * The replies of the linked hash functions meet the contracts of SHA-256, SHA-1, RIPEMD-160 and
    HASH160, if there are 1192 bytes of stack for them.
  * With the model of the runtime for all other calls, one library meets all contracts of the loop.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {lib : Library} {d fee cost : Nat} {I : Word → Prop}
  {start : Memory} {s t : State} {digest bytes : List UInt8} {k n : Nat}

/-- Each byte of a stored digest. -/
private theorem Stamped.byte (h : Stamped p H k n digest s t) (size : digest.length = n) (i : Nat)
    (lt : i < n) (small : n < 2 ^ 64) :
    t.mem (s.regs 4 + 8 + word i) = (digest.getD i 0).toBitVec := by
  have len : (word n).toNat = n := by
    rw [word, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt small
  rw [← h.1, ShaReply.argument, List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; omega),
    List.getElem_ofFn]

section

variable (all : Hashed p H) (deep : 1192 ≤ d)

include all deep

/-- The linked code of the SHA-256 digest meets its contracts. -/
theorem sha_joined (some' : H.charge 32 ≤ fee) (assert : ShaCalls p lib H d fee)
    (wall : Walled p H) (user : Canonical p) : ShaWrites p (joined p H lib) H d fee where
  write I start msg input s e sink fits size room source clear actual := by
    refine (HashAsked.write e sink fits size room.1 room.2 source clear deep).joined all
      fun t reply => ?_
    obtain ⟨-, stream, effect⟩ := reply.write e.run.pc
    have count : (s.regs 1).toNat = input.length := by
      rw [size, word, BitVec.toNat_ofNat]
      omega
    have at_ := stream msg sink.stream (by omega)
    rw [sliced, actual] at at_
    exact ⟨reply.back, at_, effect⟩
  sum I start msg s e sink fits nil room := by
    refine (HashAsked.sum e sink fits nil (some'.trans room) deep).joined all fun t reply => ?_
    obtain ⟨size, cap, read, free, live, bytes, effect⟩ := reply.sum e.run.pc
    exact ⟨reply.back, size, cap, read, free, live, bytes.trans sink.stream.finish,
      effect.weaken some'⟩
  single I start input s e fits size room source actual := by
    refine (HashAsked.single (.inl e.run.pc) ⟨by decide, fun _ => le_rfl⟩ ⟨e.run.low, e.run.high⟩
      e.canonical e.frame fits size room.1 room.2 source deep).joined all fun t reply => ?_
    obtain ⟨bytes, effect⟩ := reply.sha256 e.run.pc
    rw [sliced, actual] at bytes
    exact ⟨reply.back, bytes, effect⟩
  assertion I start s e h1 h2 h3 h4 := (assert.assertion I start s e h1 h2 h3 h4).joined
    (e.out (by decide)) fun t r => r.2.2.tame wall user e (e.slots (by decide))
  silent s t pc reply := ((reply.1 (by unfold HashEntry; rw [pc]; decide)).write pc).1

/-- The linked code of HASH160 meets its contract. -/
theorem hash160_joined (user : Canonical p) : PayToHash.Hashes160 p (joined p H lib) H d fee :=
  fun I start s bytes e size room legal source stored _ => by
    have few := user.short source.1
    refine (HashAsked.single (.inr (.inr (.inr e.run.pc))) ⟨le_rfl, fun pc =>
      absurd (e.run.pc.symm.trans pc) (by decide)⟩ ⟨e.run.low, e.run.high⟩ e.canonical e.frame
      (by omega) size room legal source deep).joined all fun t reply => ?_
    have done := reply.hash160 e.run.pc
    rw [sliced, ShaReply.reads size (by omega) stored] at done
    exact ⟨reply.back, fun i lt => done.byte (Hash160.hash160_length _) i lt (by decide),
      done.2.weaken (Nat.zero_le _)⟩

/-- The linked code of RIPEMD-160 meets its contract. -/
theorem ripemd_joined : HashRoutine p (joined p H lib) H I start
    (btcdAMD64Ripemd160Base, btcdAMD64Ripemd160) 20 d fee Ripemd160.ripemd160 :=
  fun s bytes e size room legal source stored few _ => by
    refine ((HashAsked.single (.inr (.inl e.run.pc)) ⟨by decide, fun pc =>
      absurd (e.run.pc.symm.trans pc) (by decide)⟩ ⟨e.run.low, e.run.high⟩ e.canonical e.frame
      (by omega) size room legal source deep).joined all fun t reply => ?_).run fun _ h => .done h
    have done := reply.ripemd160 e.run.pc
    rw [sliced, ShaReply.reads size (by omega) stored] at done
    exact ⟨reply.back, fun i lt => done.byte (Ripemd160.ripemd160_length _) i lt (by decide),
      (done.2.mono fun r one => by
        obtain rfl := List.mem_singleton.mp one
        exact ⟨_, .head _, 0, (BitVec.add_zero _).symm, by dsimp only; omega⟩).weaken
          (Nat.zero_le _)⟩

/-- The linked code of SHA-1 meets its contract. -/
theorem sha1_joined : HashRoutine p (joined p H lib) H I start
    (btcdAMD64Sha1SumBase, btcdAMD64Sha1Sum) 20 d fee Sha1.sha1 :=
  fun s bytes e size room legal source stored few _ => by
    refine ((HashAsked.single (.inr (.inr (.inl e.run.pc))) ⟨by decide, fun pc =>
      absurd (e.run.pc.symm.trans pc) (by decide)⟩ ⟨e.run.low, e.run.high⟩ e.canonical e.frame
      (by omega) size room legal source deep).joined all fun t reply => ?_).run fun _ h => .done h
    have done := reply.sha1 e.run.pc
    rw [sliced, ShaReply.reads size (by omega) stored] at done
    exact ⟨reply.back, fun i lt => done.byte (Sha1.sha1_length _) i lt (by decide),
      (done.2.mono fun r one => by
        obtain rfl := List.mem_singleton.mp one
        exact ⟨_, .head _, 0, (BitVec.add_zero _).symm, by dsimp only; omega⟩).weaken
          (Nat.zero_le _)⟩

end

namespace Services

variable {A : GoBump writerAssert}

/-- The library for a whole spend: the replies of the linked hash functions and the model of the
Go runtime for all other calls. Its heap has room only while the assertion cache is valid. -/
noncomputable def splitLibrary (p : Permissions) (A : GoBump writerAssert) : Library :=
  joined p (A.heap.guarded writerAssert p) (loopLibrary A)

local notation "G" => GoHeap.guarded (GoBump.heap A) writerAssert p

private theorem low {depth slots : Nat} {base : Word} {code : Array (BitVec 8)}
    (e : GoEnter p G depth slots base code I start s) :
    GoEnter p A.heap depth slots base code I start s :=
  ⟨e.run, e.loaded, e.canonical, e.frame.unguard⟩

/-- The library verifies ECDSA signatures with any depth of stack. -/
theorem split_verifies (user : Canonical p) (wall : Walled p G) (I : Word → Prop)
    (start : Memory) : Ecdsa.Verifies p (splitLibrary p A) G d fee I start :=
  fun _ _ _ _ e one two three _ _ _ _ =>
    ((verify_answers (low e) one two three).joined (e.out (by decide))
      fun _ r => r.2.2.guarded.tame wall user e (e.slots (by decide))).run
        fun _ r => .done ⟨r.1, r.2.1, r.2.2.guarded⟩

/-- One library meets all contracts of the loop. -/
theorem split_services (u : Usable p A) (user : Canonical p) (wall : Walled p G)
    (deep : 1192 ≤ d) : Loop.Runtime p (splitLibrary p A) G ⟨d, 32, 0, 32, 0, 0, 32⟩ := by
  have old := (loop_services u d).guarded
  have all := hash_replies u
  have sums : ShaWrites p (splitLibrary p A) G d 32 :=
    sha_joined all deep le_rfl old.sums wall user
  exact {
    signing := fun I start =>
      have sign := old.signing I start
      { copies := sign.copies.joined
        compares := sign.compares.joined
        slices := sign.slices.joined wall user
        makes := sign.makes.joined wall user
        targets := sign.targets.joined wall user
        boxes := sign.boxes.joined wall user
        sha := sums
        pool := sign.pool.joined wall user
        keys := fun _ _ e slice _ _ => ((key_answers (low e) slice).joined (e.out (by decide))
          fun _ r => r.2.2.guarded.tame wall user e (e.slots (by decide))).run
            fun _ r => .done ⟨r.1, r.2.1, r.2.2.guarded⟩
        signatures := fun _ _ e slice _ _ =>
          ((signature_answers (low e) slice).joined (e.out (by decide))
            fun _ r => r.2.2.guarded.tame wall user e (e.slots (by decide))).run
              fun _ r => .done ⟨r.1, r.2.1, r.2.2.guarded⟩
        verifies := split_verifies user wall I start
        classifies := fun _ e _ _ _ _ own _ =>
          ((error_answers (low e)).joined (e.out (by decide))
            fun _ r => r.2.2.guarded.tame wall user e
              (List.forall_mem_cons.mpr ⟨own.write, e.slots (by decide)⟩)).run
                fun _ r => .done ⟨r.1, r.2.1, r.2.2.guarded⟩ }
    joins := old.joins.joined wall user
    joinsFour := old.joinsFour.joined wall user
    grows := old.grows.joined wall user
    hashes := {
      create := old.hashes.create.joined wall user
      ripemd := fun _ _ => ripemd_joined all deep
      sha1 := fun _ _ => sha1_joined all deep }
    sums := sums.toShaCalls
    hash160 := hash160_joined all deep user }

end Services

end BtcLean.Impl.ISA.X86
