module Repro_logand_mask

open Core_models
open Spec.Intrinsics

// want to derive False.
let falsity () : Lemma False =

  // 1. a valid signed 8-bit input.
  let value : int_t I8 = mk_int 0 in

  // 2. keep the lowest 7 bits.
  let m : nat = 7 in

  // 3. a signed 8-bit integer has 8 bits and a maximum value of 127.
  let bit_width = bits I8 in
  let max_value = maxint I8 in
  assert_norm (bit_width == 8);
  assert_norm (max_value == 127);

  // 4. the lemma's stated condition holds: 7 is less than 8.
  assert_norm (m < bit_width);

  // 5.compute 2^7 as an integer, without any i8 overflow.
  let power = pow2 m in
  assert_norm (power == 128);

  // 6. import the lemma's claim for I8, it uses admit() without a proof.
  logand_mask_lemma_forall #I8;

  // 7. instantiate its "for all a, m" statement with value = 0 and m = 7.
  assert (
    m < bit_width ==>
    (power < max_value /\
     logand value (sub #I8 (mk_int #I8 power) (mk_int #I8 1)) ==
     mk_int (v value % power))
  );

  // 8. extract the first promised conclusion.
  assert (power < max_value);

  // 9. substitute the computed values.
  assert (128 < 127);
  assert False