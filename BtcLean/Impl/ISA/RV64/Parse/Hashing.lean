import BtcLean.Impl.ISA.RV64.Parse.HashSink

/-!
  # The state between two pieces of a hashed transaction in Core on RV64

  Checked claims:
  * `Hashing.next`: the state after one more piece.
  * `Hashing.stores`: the state survives stores to the locals of the function.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Core.Sha (Buffered)
open Chain Wide

/-- The function has hashed the message up to the bytes `left`. It was entered
with the registers `r` and the memory `m`. The hasher is at `h`. -/
structure Hashing (p : Permissions) (lib : Library) (cell h : Word) (r : Nat → Word) (m : Memory)
    (message left : List UInt8) (heap : Memory) : Prop where
  /-- The code and the library. -/
  env : HashEnv p lib cell heap
  /-- The return address. -/
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  /-- The caller's register 8. -/
  s8 : readLE heap (r 2 - 16#64) 8 = r 8
  /-- The caller's register 9. -/
  s9 : readLE heap (r 2 - 24#64) 8 = r 9
  /-- The caller's register 18. -/
  s18 : readLE heap (r 2 - 32#64) 8 = r 18
  /-- The caller's register 19. -/
  s19 : readLE heap (r 2 - 40#64) 8 = r 19
  /-- The caller's register 20. -/
  s20 : readLE heap (r 2 - 48#64) 8 = r 20
  /-- The caller's register 21. -/
  s21 : readLE heap (r 2 - 56#64) 8 = r 21
  /-- The caller's register 22. -/
  s22 : readLE heap (r 2 - 64#64) 8 = r 22
  /-- The caller's register 23. -/
  s23 : readLE heap (r 2 - 72#64) 8 = r 23
  /-- The caller's register 24. -/
  s24 : readLE heap (r 2 - 80#64) 8 = r 24
  /-- The caller's register 25. -/
  s25 : readLE heap (r 2 - 88#64) 8 = r 25
  /-- The copy of the guard. -/
  sg : readLE heap (r 2 - 104#64) 8 = readLE heap cell 8
  /-- The message so far. -/
  prior : ∃ done, done ++ left = message ∧ Buffered heap h done
  /-- Everything else is unchanged. -/
  changes : Changes [(r 2 - 4320#64, 4320), (h, 104)] m heap

variable {p : Permissions} {lib : Library} {cell q h : Word} {m heap out : Memory}
  {r u : Nat → Word} {message left more : List UInt8}

/-- One more piece of the message. -/
theorem Hashing.next (s : Hashing p lib cell h r m message left heap)
    (sink : HashSink p r (r 11) h 4320 m)
    (changes : Changes [(r 2 - 4320#64, 4216), (h, 104)] heap out) (keep : Frozen p heap out)
    (prior : ∃ done, done ++ more = message ∧ Buffered out h done) :
    Hashing p lib cell h r m message more out := by
  have ⟨env, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, sg, _, since⟩ := s
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, _, _, _⟩ := env.host
  have ⟨link, stack, stream, target, object, one, two, three⟩ := sink
  exact ⟨env.frozen keep, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, prior,
    since.trans (changes_parts changes (by simpa using ⟨.inl (by region), .inr .refl⟩))⟩

/-- Stores to the stack change writable bytes only. -/
theorem HashSink.silent (sink : HashSink p r q h 4320 m)
    (changes : Changes [(r 2 - 4320#64, 4320)] heap out) : Frozen p heap out := fun x fixed => by
  refine changes x fun a mem => Nat.not_lt.mp fun hit => fixed ?_
  obtain rfl : a = (r 2 - 4320#64, 4320) := by simpa using mem
  have own := sink.stack.write.2 _ hit
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at own

/-- So do stores to the locals. -/
theorem HashSink.quiet (sink : HashSink p r q h 4320 m)
    (changes : Changes [(r 2 - 4320#64, 4216)] heap out) : Frozen p heap out :=
  sink.silent (changes_parts changes (by simpa using (by region :
    Part (r 2 - 4320#64, 4216) (r 2 - 4320#64, 4320))))

/-- Stores to the locals and to the stack below. -/
theorem Hashing.stores (s : Hashing p lib cell h r m message left heap)
    (sink : HashSink p r (r 11) h 4320 m)
    (changes : Changes [(r 2 - 4320#64, 4216)] heap out) :
    Hashing p lib cell h r m message left out := by
  obtain ⟨done, all, prior⟩ := s.prior
  have two := sink.two
  exact s.next sink (changes.mono (by simp)) (sink.quiet changes)
    ⟨done, all, buffered_across prior changes (by region)⟩

end BtcLean.Impl.ISA.RV64.Parse
