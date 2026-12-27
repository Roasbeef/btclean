import BtcLean.Impl.ISA.RV64.Parse.FailHost
import BtcLean.Impl.ISA.X86.Parse.FailLibrary
import BtcLean.Impl.ISA.X86.Parse.Thrown

/-!
  # What Core on x86-64 needs to build a read failure

  Besides the library functions a reader uses the texts of the failures, which
  are read-only data of the binary.

  Checked claims:
  * These facts hold after every change of writable bytes.
  * `describe_needs`: a new object can be passed to its constructor.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Chain (TextAt Since unused_grant Unused Unused.apart taken_part)
open BtcLean.Impl.ISA.RV64.Parse (failRoom quiet_stores)
open BtcLean.Impl.ISA.Symbolic
open Chain Wide

/-- The addresses of the texts: the end of the data, two texts about a compact
size and two texts about a transaction. -/
def failTexts : List Word := [0xbd4498, 0xbd4be0, 0xbd4c00, 0xbd8d80, 0xbd8da2]

/-- The functions and the texts for a read failure. -/
structure FailHost (p : Permissions) (H : Heap (UserData p)) (lib : Library) (kind : Word)
    (m : Memory) : Prop where
  /-- The functions. -/
  cover : lib.Covers (failLibrary H kind)
  /-- The texts. -/
  texts : ∀ a ∈ failTexts, ∃ n ≤ 1024, TextAt (user p) a n m

variable {p : Permissions} {H : Heap (UserData p)} {lib : Library} {kind obj a b fs : Word}
  {c d n : Nat} {m mid heap out : Memory} {r : Nat → Word} {f : Flags} {S : List (Word × Nat)}

/-- The facts survive changes of writable bytes. -/
theorem FailHost.frozen (h : FailHost p H lib kind m) (keep : Frozen (user p) m heap) :
    FailHost p H lib kind heap :=
  ⟨h.cover, fun a mem => by
    obtain ⟨n, small, text⟩ := h.texts a mem
    exact ⟨n, small, text.frozen keep⟩⟩

/-- A new object can be passed to its constructor. The run started in `m` and
has since changed only its stack `s`, the object and unused bytes. -/
theorem describe_needs {s q : Word × Nat} (host : FailHost p H lib kind out)
    (text : r 6 ∈ failTexts) (one : Since H [] [s] c m mid)
    (grant : H.Grant [q] mid heap 32 (r 7)) (part : Part q s) (two : Since H [] [s] 0 heap out)
    (taken : H.Owned m s.1 s.2) (room : ∃ k, H.room m (k + (c + (failRoom + 1))))
    (low : Part (r 4 - 4096#64, 4096) s) (code : Part (r 2, 16) s)
    (gap : Apart (r 4 - 4096#64, 4096) (r 2, 16)) (shown : Shown (reads p) 8 (r 2, 16))
    (number : readLE out (r 2) 4 = 1#64) (value : readLE out (r 2 + 8#64) 8 = kind) :
    FailService.needs H kind ⟨11658400#64, r, f, out, fs⟩ .describe := by
  have new : Unused H mid (r 7, 32) := unused_grant grant
  have off : Apart (r 7, 32) s := new.apart (one.owned taken)
  have step := one.trans ((Since.grant grant).parts (T := [s]) (by simpa using part)) (by simp)
    (by simpa using .inl .refl)
  have grown := step.owned taken
  obtain ⟨j, all⟩ := two.left (d := failRoom) <| step.left (d := failRoom) <| by
    obtain ⟨j, all⟩ := room
    exact ⟨j, by rwa [show c + units 32 + failRoom = c + (failRoom + 1) by simp [units]; omega]⟩
  have span := grant.span
  exact ⟨⟨⟨grant.aligned, span.1, fun i lt => (span.2 i lt).1⟩, span.1,
      fun i lt => (span.2 i lt).2⟩, two.owned grant.owned, host.texts _ text, shown,
    taken_part (two.owned grown) code, number, value, (off.mono_right low).symm, gap,
    off.mono_right code, j, all⟩

/-- The first call has room, and the stack is in use. -/
theorem leads_failing {pc : Word} {post : State → Prop} (taken : H.Owned m a n)
    (room : ∃ k, H.room m (k + (failRoom + 1))) (changes : Changes [(a, n)] m heap)
    (k : Since H [] [(a, n)] 0 m heap → (∃ k, H.room heap (k + 1)) →
      Leads p lib ⟨pc, r, f, heap, fs⟩ post) : Leads p lib ⟨pc, r, f, heap, fs⟩ post := by
  have one := Since.changes changes (List.forall_mem_singleton.mpr taken)
  obtain ⟨j, all⟩ := room
  exact k one ⟨j + failRoom, one.room _ (by rwa [Nat.add_zero, Nat.add_assoc])⟩

/-- The call of the constructor in a run that builds a failure. -/
theorem leads_describing {s q q' : Word × Nat} {m1 m2 m3 : Memory} {text code : Word}
    (host : FailHost p H lib kind out) (link : Canonical (readLE out (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4104#64, 4104))
    (top : Shown (reads p) 8 (r 4, 8)) (r7 : r 7 = obj)
    (r6 : r 6 = text) (r2 : r 2 = code) (known : text ∈ failTexts)
    (taken : H.Owned m s.1 s.2) (room : ∃ k, H.room m (k + (failRoom + 1)))
    (one : Since H [] [s] 0 m mid) (grant : H.Grant [q] mid m1 32 obj) (part : Part q s)
    (stores : Changes [s] m1 m2) (quiet : H.Quiet [q'] m2 m3) (part' : Part q' s)
    (stores' : Changes [s] m3 out) (low : Part (r 4 - 4096#64, 4096) s) (inside : Part (code, 16) s)
    (gap : Apart (r 4 - 4096#64, 4096) (code, 16)) (shown : Shown (reads p) 8 (code, 16))
    (number : readLE out code 4 = 1#64) (value : readLE out (code + 8#64) 8 = kind) :
    Leads p lib ⟨11658400#64, r, f, out, fs⟩ (Handed H ⟨11658400#64, r, f, out, fs⟩
      [(r 7, 32), (r 4 - 4096#64, 4096)] fun _ _ => True) := by
  subst r7 r6 r2
  have step := one.trans ((Since.grant grant).parts (T := [s]) (by simpa using part)) (by simp)
    (by simpa using .inl .refl)
  exact leads_describe host.cover link df stack top (describe_needs host known one grant part
    (quiet_stores (step.owned taken) stores part' quiet stores') taken
    (by simpa only [Nat.zero_add] using room) low inside gap shown number value)

/-- The program is at the entry of `__cxa_throw`. -/
theorem leads_thrown {post : State → Prop} (kind : r 6 = 16489304#64)
    (finish : r 2 = 11656720#64)
    (k : Thrown ⟨11530960#64, r, f, m, fs⟩ → post ⟨11530960#64, r, f, m, fs⟩) :
    Leads p lib ⟨11530960#64, r, f, m, fs⟩ post := .done (k ⟨rfl, kind, finish⟩)

/-- Find the value of a register that was written. -/
macro (name := xValueTactic) "x_value" : tactic =>
  `(tactic| (simp only [↓readPut, readKnown] <;> exact rfl))

/-- Build a failure and throw it. The run is behind the last branch in front of
the first call. The first term names the function, then come the facts about
the code and about the failure, then that the stack was in use in an earlier
memory and that this memory had enough room. Since then only the stack has
changed. What remains is the claim about the call of `__cxa_throw`. -/
syntax "x_fail " term " using " ident ident " from " term ", " term : tactic

set_option hygiene false in
macro_rules
  | `(tactic| x_fail $name using $code $fail from $taken, $room) => `(tactic|
    (have code' := $code $name
     x_run code'
     refine leads_failing $taken $room (by region) fun one first => ?_
     x_heap (leads_allocate (FailHost.cover $fail)) with q1 m2 same1 keeps1 ⟨grant, _⟩
     have code' := $code $name
     x_run code'
     x_heap (leads_category (FailHost.cover $fail)) with q2 m3 same2 keeps2 ⟨quiet, kindIs⟩
     have code' := $code $name
     x_run code'
     refine leads_handed (leads_describing $fail (by x_side) (by x_side) (by x_side) (by x_side)
       (by x_value) (by x_value) (by x_value) (by decide) $taken $room one grant (by region)
       (by region) quiet (by region) (by region) (by x_side) (by region) (by x_side) (by region)
       (by first | (x_fact; done) | (x_fact; decide)) (by x_fact)) (by assumption) ?_
     intro q3 f3 m4 top kept forward keeps3 out frozen
     try simp only [↓readPut, addLiterals, subLiteral, BitVec.add_assoc, BitVec.add_zero] at top
     x_transport frozen
     simp only [↓readPut, readKnown, readMemory]
     have code' := $code $name
     x_run code'
     refine leads_thrown (by x_fact) (by x_fact) fun thrown => ?_))

end BtcLean.Impl.ISA.X86.Parse
