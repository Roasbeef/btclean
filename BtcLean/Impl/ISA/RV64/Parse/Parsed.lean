import BtcLean.Impl.ISA.RV64.Parse.FailHost
import BtcLean.Impl.ISA.RV64.Parse.GuardIs
import BtcLean.Impl.ISA.RV64.Parse.StreamAt

/-!
  # The outcome of a reader of Core on RV64

  A reader takes a value from the stream. The specification has a decoder for
  the same bytes. If the decoder accepts, the reader returns, the value is in
  memory and the stream has the remaining bytes. If the decoder refuses, the
  reader throws.

  Checked claims:
  * `leads_parsed`: the caller of a reader continues with the value, or its own
    run ends with the same failure.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open CoreSha (Back saved)
open Chain Wide

/-- The room that a reader may use for the bytes that it took from the stream,
with `w` units for each byte. -/
def cost (w : Nat) (bs rest : List UInt8) : Nat := w * (bs.length - rest.length)

/-- The allocator has room for requests of `n` units. -/
abbrev Room {ok : Word → Prop} (H : Heap ok) (m : Memory) (n : Nat) : Prop :=
  ∃ k, H.room m (k + n)

/-- The outcome of a reader that was entered in `s` with the bytes `bs` in the
stream. Since then it has changed only the ranges `S` and unused bytes, and it
has used at most `w` units of the allocator for each byte that it took. The
decoder of the specification gives `answer`, and `good` says where the value
is. -/
def Parsed {p : Permissions} {α : Type} (H : Heap (Data p)) (w : Nat) (s : State) (a b : Word)
    (size : Nat) (S : List (Word × Nat)) (bs : List UInt8) (answer : Option (α × List UInt8))
    (good : α → (Nat → Word) → Memory → Prop) (t : State) : Prop :=
  (∃ x rest, answer = some (x, rest) ∧ rest.length ≤ bs.length ∧ Back s t ∧
    Since H [] S (cost w bs rest) s.mem t.mem ∧ StreamAt p H a b size rest t.mem ∧
    good x t.regs t.mem) ∨ (answer = none ∧ Thrown t)

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m mid heap : Memory}
  {r : Nat → Word} {a b pc : Word} {size n k w c d : Nat} {S T : List (Word × Nat)}
  {bs cs rest : List UInt8} {α : Type} {answer : Option (α × List UInt8)}
  {good : α → (Nat → Word) → Memory → Prop} {post : State → Prop}

/-- One more step, inside the same ranges. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Chain.Since.inside (h : Since H [] S c m mid)
    (step : Since H [] T d mid heap) (inside : Covered T S) : Since H [] S (c + d) m heap :=
  h.trans step (by simp) fun q mem => .inl (inside q mem)

/-- A reader that took no room. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Chain.Since.free (h : Since H [] S (cost 0 bs rest) m heap) :
    Since H [] S 0 m heap := h.less (by simp [cost])

/-- The room that is left behind a step. -/
theorem Room.after (h : Room H m n) (step : Since H [] S c m heap) (le : c + k ≤ n) :
    Room H heap k := by
  obtain ⟨j, all⟩ := h
  exact ⟨j + (n - (c + k)), step.room _ (by
    rwa [show j + (n - (c + k)) + k + c = j + n by omega])⟩

/-- The room behind a step without requests. -/
theorem Room.still (h : Room H m n) (step : Since H [] S 0 m heap) : Room H heap n :=
  h.after step (by omega)

/-- Less room. -/
theorem Room.less (h : Room H m n) (le : k ≤ n) : Room H m k :=
  h.after (S := []) .refl (by omega)

/-- The effect of the stores since an earlier memory. -/
theorem leads_since (own : ∀ q ∈ S, H.Owned m q.1 q.2) (changes : Changes S m heap)
    (k : Since H [] S 0 m heap → Leads p lib ⟨pc, r, heap⟩ post) :
    Leads p lib ⟨pc, r, heap⟩ post := k (.changes changes own)

/-- A called reader and the rest of its caller. -/
theorem leads_parsed
    (h : Leads p lib ⟨pc, r, m⟩ (Parsed H w ⟨pc, r, m⟩ a b size S bs answer good))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (bad : answer = none → ∀ t, Thrown t → post t)
    (k : ∀ x rest q heap, answer = some (x, rest) → rest.length ≤ bs.length → q 2 = r 2 →
      Keeps saved q r → Since H [] S (cost w bs rest) m heap → StreamAt p H a b size rest heap →
      good x q heap → Frozen p m heap → Leads p lib ⟨r 1, q, heap⟩ post) :
    Leads p lib ⟨pc, r, m⟩ post := by
  refine (h.frozen keep).bind fun t both => ?_
  obtain ⟨⟨x, rest, found, less, ⟨at_, top, kept⟩, since, feed, out⟩ | ⟨none, thrown⟩,
    same⟩ := both
  · obtain ⟨_, q, heap⟩ := t
    subst at_
    exact k x rest q heap found less top kept since feed out same
  · exact .done (bad none t thrown)

/-- A return through the link register with the caller's registers. -/
theorem parsed_back {x : Word} {u : Nat → Word} {y : α} (link : (r 1).toNat % 2 = 0)
    (at_ : x = r 1) (top : u 2 = r 2) (kept : Keeps saved u r) (found : answer = some (y, rest))
    (less : rest.length ≤ bs.length) (since : Since H [] S (cost w bs rest) m heap)
    (feed : StreamAt p H a b size rest heap) (ok : good y u heap) :
    Leads p lib ⟨x &&& 18446744073709551614#64, u, heap⟩
      (Parsed H w ⟨pc, r, m⟩ a b size S bs answer good) := by
  refine .done (.inl ⟨y, rest, found, less, ⟨?_, top, kept⟩, since, feed, ok⟩)
  subst at_
  exact Symbolic.even_target _ link

/-- Call a reader. The second term is the claim about a failure. The names are
those of the value, the remaining bytes, the new registers and the new memory,
then of the decoder's answer, the number of remaining bytes, the fact that only
writable bytes changed, the bound on the changes, the stream and the result. -/
syntax "rv_read " term " or " term " with " ident ident ident ident ident ident ident ident ident
  rcasesPat : tactic

macro_rules
  | `(tactic| rv_read $spec or $bad with $x $rest $q $heap $found $less $same $since $feed
      $out) => `(tactic|
    (refine leads_parsed (by apply $spec <;> rv_side) (by assumption) $bad ?_
     intro $x $rest $q $heap $found $less top kept $since $feed out frozen
     have $same := frozen
     rv_settle kept
     try simp only [↓readPut] at top $since:ident out
     rv_transport frozen
     simp only [↓readPut, readKnown]
     revert out
     rintro $out:rcasesPat))

end BtcLean.Impl.ISA.RV64.Parse
