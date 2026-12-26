module
public import StanleyRed.Subdivision.Paths

/-! Subdivision of finite trees.
* `Routes` specifies the actual paths over the edge set of a finite simple graph.
* `subdivision_iff_routes` identifies this definition with rooted expansion.
* `recognition_by_paths` tests only the bare unrooted cut polynomial.
* `Routes.inverse` works for every positive marked part, including a singleton.
* `Routes.iso_iff`, `Routes.strict_descent` and `minimal_no_paths` concern unrooted
  isomorphism, descent of nonisomorphic pairs, and exclusion from a minimal pair.
-/
